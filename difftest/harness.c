#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*three_buffers)(void *, void *, void *);

extern uint64_t bignum_add_p384(void *, void *, void *);
extern uint64_t bignum_sub_p384(void *, void *, void *);
extern uint64_t bignum_neg_p384(void *, void *, void *);
extern uint64_t bignum_nonzero_6(void *, void *, void *);
extern uint64_t bignum_littleendian_6(void *, void *, void *);
extern uint64_t bignum_fromlebytes_6(void *, void *, void *);
extern uint64_t bignum_tolebytes_6(void *, void *, void *);
extern uint64_t bignum_deamont_p384(void *, void *, void *);
extern uint64_t bignum_deamont_p384_alt(void *, void *, void *);
extern uint64_t bignum_tomont_p384(void *, void *, void *);
extern uint64_t bignum_tomont_p384_alt(void *, void *, void *);
extern uint64_t bignum_montmul_p384_alt(void *, void *, void *);
extern uint64_t bignum_montsqr_p384_alt(void *, void *, void *);
extern uint64_t bignum_montinv_p384(void *, void *, void *);

struct function {
    const char *name;
    three_buffers call;
    int buffers;
};

static const struct function functions[] = {
    {"bignum_add_p384", bignum_add_p384, 3},
    {"bignum_sub_p384", bignum_sub_p384, 3},
    {"bignum_neg_p384", bignum_neg_p384, 2},
    {"bignum_nonzero_6", bignum_nonzero_6, 1},
    {"bignum_littleendian_6", bignum_littleendian_6, 2},
    {"bignum_fromlebytes_6", bignum_fromlebytes_6, 2},
    {"bignum_tolebytes_6", bignum_tolebytes_6, 2},
    {"bignum_deamont_p384", bignum_deamont_p384, 2},
    {"bignum_deamont_p384_alt", bignum_deamont_p384_alt, 2},
    {"bignum_tomont_p384", bignum_tomont_p384, 2},
    {"bignum_tomont_p384_alt", bignum_tomont_p384_alt, 2},
    {"bignum_montmul_p384_alt", bignum_montmul_p384_alt, 3},
    {"bignum_montsqr_p384_alt", bignum_montsqr_p384_alt, 2},
    {"bignum_montinv_p384", bignum_montinv_p384, 2},
};

static void print_hex(const uint8_t *bytes, size_t length) {
    for (size_t i = 0; i < length; i++) printf("%02x", bytes[i]);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: harness FUNCTION SEED\n");
        return 2;
    }
    const struct function *chosen = NULL;
    for (size_t i = 0; i < sizeof functions / sizeof functions[0]; i++)
        if (strcmp(functions[i].name, argv[1]) == 0) chosen = &functions[i];
    if (!chosen) return 2;
    srand((unsigned)atoi(argv[2]));
    uint8_t buffers[3][48];
    for (int b = 0; b < 3; b++)
        for (int i = 0; i < 48; i++) buffers[b][i] = (uint8_t)rand();
    if (atoi(argv[2]) % 4 == 0)
        for (int b = 1; b < 3; b++)
            for (int i = 0; i < 48; i++) buffers[b][i] = (uint8_t)(i % 3 ? 0xff : 0);
    printf("in");
    for (int b = 0; b < chosen->buffers; b++) {
        printf(" ");
        print_hex(buffers[b], 48);
    }
    printf("\n");
    uint64_t returned = chosen->call(buffers[0], buffers[1], buffers[2]);
    for (int b = 0; b < chosen->buffers; b++) {
        print_hex(buffers[b], 48);
        printf("\n");
    }
    printf("x0=0x%016llx\n", (unsigned long long)returned);
    return 0;
}
