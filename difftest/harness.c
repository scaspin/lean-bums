#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*entry_point)(uint64_t, uint64_t, uint64_t, uint64_t);

struct function {
    const char *name;
    const char *file;
    entry_point call;
    int buffers;
    int sizes[3];
    int scalars;
    uint64_t scalar_limit;
    int compare_result;
};

#ifdef SUITE_P256
#define FUNCTIONS(X) \
    X(ecp_nistz256_mul_mont, "p256-armv8-asm", 3, 32, 32, 32, 0, 0, 0) \
    X(ecp_nistz256_sqr_mont, "p256-armv8-asm", 2, 32, 32, 0, 0, 0, 0) \
    X(ecp_nistz256_div_by_2, "p256-armv8-asm", 2, 32, 32, 0, 0, 0, 0) \
    X(ecp_nistz256_mul_by_2, "p256-armv8-asm", 2, 32, 32, 0, 0, 0, 0) \
    X(ecp_nistz256_mul_by_3, "p256-armv8-asm", 2, 32, 32, 0, 0, 0, 0) \
    X(ecp_nistz256_sub, "p256-armv8-asm", 3, 32, 32, 32, 0, 0, 0) \
    X(ecp_nistz256_neg, "p256-armv8-asm", 2, 32, 32, 0, 0, 0, 0) \
    X(ecp_nistz256_ord_mul_mont, "p256-armv8-asm", 3, 32, 32, 32, 0, 0, 0) \
    X(ecp_nistz256_ord_sqr_mont, "p256-armv8-asm", 2, 32, 32, 0, 1, 8, 0) \
    X(ecp_nistz256_point_double, "p256-armv8-asm", 2, 96, 96, 0, 0, 0, 0) \
    X(ecp_nistz256_point_add, "p256-armv8-asm", 3, 96, 96, 96, 0, 0, 0) \
    X(ecp_nistz256_point_add_affine, "p256-armv8-asm", 3, 96, 96, 64, 0, 0, 0)
#elif defined(SUITE_V)
#define FUNCTIONS(X) \
    X(vec_memory_shapes, "vecmem", 2, 512, 512, 0, 0, 0, 0) \
    X(vec_struct_shapes, "vecmem", 2, 512, 512, 0, 0, 0, 0) \
    X(vec_replicate_shapes, "vecmem", 2, 512, 512, 0, 0, 0, 0)
#elif defined(SUITE_B)
#define FUNCTIONS(X) \
    X(bn_add_words, "bn-armv8", 3, 256, 256, 256, 1, 32, 1) \
    X(bn_sub_words, "bn-armv8", 3, 256, 256, 256, 1, 32, 1) \
    X(sha1_block_data_order_nohw, "sha1-armv8", 2, 20, 256, 0, 1, 4, 0) \
    X(beeu_mod_inverse_vartime, "p256_beeu-armv8-asm", 3, 32, 32, 32, 0, 0, 1)
#else
#define FUNCTIONS(X) \
    X(bignum_add_p384, "bignum_add_p384", 3, 48, 48, 48, 0, 0, 0) \
    X(bignum_sub_p384, "bignum_sub_p384", 3, 48, 48, 48, 0, 0, 0) \
    X(bignum_neg_p384, "bignum_neg_p384", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_nonzero_6, "bignum_nonzero_6", 1, 48, 0, 0, 0, 0, 1) \
    X(bignum_littleendian_6, "bignum_littleendian_6", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_fromlebytes_6, "bignum_littleendian_6", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_tolebytes_6, "bignum_littleendian_6", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_deamont_p384, "bignum_deamont_p384", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_deamont_p384_alt, "bignum_deamont_p384", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_tomont_p384, "bignum_tomont_p384", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_tomont_p384_alt, "bignum_tomont_p384", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_montmul_p384_alt, "bignum_montmul_p384_alt", 3, 48, 48, 48, 0, 0, 0) \
    X(bignum_montsqr_p384_alt, "bignum_montsqr_p384_alt", 2, 48, 48, 0, 0, 0, 0) \
    X(bignum_montinv_p384, "bignum_montinv_p384", 2, 48, 48, 0, 0, 0, 0)
#endif

#define DECLARE(name, ...) extern uint64_t name(uint64_t, uint64_t, uint64_t, uint64_t);
#define ENTRY(name, file, buffers, s0, s1, s2, scalars, limit, result) \
    {#name, file, name, buffers, {s0, s1, s2}, scalars, limit, result},

FUNCTIONS(DECLARE)

static const struct function functions[] = {FUNCTIONS(ENTRY)};

static void print_hex(const uint8_t *bytes, int length) {
    for (int i = 0; i < length; i++) printf("%02x", bytes[i]);
}

int main(int argc, char **argv) {
    const int count = (int)(sizeof functions / sizeof functions[0]);
    if (argc == 2 && strcmp(argv[1], "--list") == 0) {
        for (int i = 0; i < count; i++) printf("%s %s\n", functions[i].file, functions[i].name);
        return 0;
    }
    if (argc != 3) {
        fprintf(stderr, "usage: harness FUNCTION SEED | harness --list\n");
        return 2;
    }
    const struct function *chosen = NULL;
    for (int i = 0; i < count; i++)
        if (strcmp(functions[i].name, argv[1]) == 0) chosen = &functions[i];
    if (!chosen) return 2;
    int seed = atoi(argv[2]);
    srand((unsigned)seed);
    static uint8_t buffers[3][4096];
    for (int b = 0; b < 3; b++)
        for (int i = 0; i < 4096; i++) buffers[b][i] = (uint8_t)rand();
    if (seed % 4 == 0)
        for (int b = 1; b < 3; b++)
            for (int i = 0; i < 4096; i++) buffers[b][i] = (uint8_t)(i % 3 ? 0xff : 0);
    uint64_t args[4] = {0, 0, 0, 0};
    for (int b = 0; b < chosen->buffers; b++) args[b] = (uint64_t)(uintptr_t)buffers[b];
    for (int k = 0; k < chosen->scalars; k++)
        args[chosen->buffers + k] = 1 + (uint64_t)rand() % chosen->scalar_limit;
    printf("in");
    for (int b = 0; b < chosen->buffers; b++) {
        printf(" ");
        print_hex(buffers[b], chosen->sizes[b]);
    }
    for (int k = 0; k < chosen->scalars; k++)
        printf(" #%llu", (unsigned long long)args[chosen->buffers + k]);
    printf("\n");
    uint64_t returned = chosen->call(args[0], args[1], args[2], args[3]);
    for (int b = 0; b < chosen->buffers; b++) {
        print_hex(buffers[b], chosen->sizes[b]);
        printf("\n");
    }
    if (chosen->compare_result) printf("x0=0x%016llx\n", (unsigned long long)returned);
    return 0;
}
