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
