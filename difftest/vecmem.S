.text
.globl _vec_memory_shapes
.p2align 2
_vec_memory_shapes:
	ldr	q16, [x0]
	str	q16, [x1]
	ldp	q17, q18, [x0, #16]
	stp	q18, q17, [x1, #16]
	ld1	{v20.16b - v23.16b}, [x0], #64
	add	x9, x1, #48
	st1	{v20.4s, v21.4s, v22.4s, v23.4s}, [x9], #64
	ldr	d24, [x0, #8]!
	ldr	s25, [x0, #4]
	ldr	h26, [x0, #2]
	ldr	b27, [x0, #1]
	str	q24, [x9]
	str	q25, [x9, #16]
	str	q26, [x9, #32]
	str	q27, [x9, #48]
	ld1	{v28.8b}, [x0]
	add	x10, x9, #64
	st1	{v28.16b}, [x10]
	ldur	q29, [x0, #-3]
	stur	q29, [x9, #79]
	ldp	d30, d31, [x0], #16
	stp	d31, d30, [x9, #96]!
	str	d30, [x9, #16]
	mov	x3, #32
	ld1	{v16.2d, v17.2d}, [x0], x3
	add	x9, x9, #24
	st1	{v16.2d, v17.2d}, [x9], x3
	stp	d16, d17, [sp, #-32]!
	str	s29, [sp, #16]
	ldp	d18, d19, [sp], #32
	stp	d19, d18, [x9]
	mov	x4, #8
	ldr	q20, [x0, x4, lsl #4]
	str	h20, [x9, #16]
	strb	w3, [x9, #18]
	st1	{v29.2s}, [x9], #8
	str	b20, [x9, #12]
	ret

.globl _vec_struct_shapes
.p2align 2
_vec_struct_shapes:
	ld1	{v0.16b - v3.16b}, [x0], #64
	ld1	{v4.16b - v7.16b}, [x0]
	sub	x0, x0, #64
	ld3	{v0.8b, v1.8b, v2.8b}, [x0], #24
	st1	{v0.16b - v2.16b}, [x1], #48
	ld3	{v4.16b, v5.16b, v6.16b}, [x0], #48
	st1	{v4.16b - v6.16b}, [x1], #48
	ld2	{v16.8h, v17.8h}, [x0]
	st1	{v16.16b, v17.16b}, [x1], #32
	ld4	{v20.4s, v21.4s, v22.4s, v23.4s}, [x0], #64
	st1	{v20.16b - v23.16b}, [x1], #64
	st3	{v20.8b, v21.8b, v22.8b}, [x1], #24
	st3	{v4.16b, v5.16b, v6.16b}, [x1], #48
	st2	{v16.4s, v17.4s}, [x1], #32
	st4	{v0.2d, v1.2d, v2.2d, v3.2d}, [x1], #64
	ld1	{v8.s}[2], [x0]
	ld1	{v8.b}[15], [x0]
	ld1	{v8.d}[0], [x0]
	ld1	{v8.h}[3], [x0]
	st1	{v8.16b}, [x1], #16
	st1	{v8.s}[1], [x1]
	add	x4, x1, #4
	st1	{v8.b}[9], [x4]
	mov	x3, #8
	st1	{v8.d}[1], [x1], x3
	st1	{v8.h}[7], [x1]
	ldrb	w3, [x0, #5]
	add	x4, sp, x3
	add	x5, sp, x3, lsl #2
	sub	x4, x5, x4
	str	x4, [x1, #16]
	ret

.globl _vec_replicate_shapes
.p2align 2
_vec_replicate_shapes:
	mov	x5, x0
	ld1r	{v24.4s}, [x0]
	ld2r	{v25.8h, v26.8h}, [x0], #4
	ld3r	{v27.16b, v28.16b, v29.16b}, [x0]
	mov	x3, #24
	ld4r	{v0.2d, v1.2d, v2.2d, v3.2d}, [x0], x3
	ld1r	{v4.8b}, [x0]
	ld2r	{v5.2s, v6.2s}, [x0], #8
	st1	{v24.16b - v27.16b}, [x1], #64
	st1	{v28.16b, v29.16b}, [x1], #32
	st1	{v0.16b - v3.16b}, [x1], #64
	st1	{v4.16b - v6.16b}, [x1], #48
	sub	x5, x0, x5
	str	x5, [x1]
	ret
