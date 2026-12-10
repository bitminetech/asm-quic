/* Check boundary widths and status in the built local helper. */
.text
.globl _start
_start:
    la s1, cases
    la s2, input
    la s3, output
    li s4, 8
1:  ld t0, 0(s1)
    sd t0, 0(s2)
    li t0, -1
    sd t0, 0(s3)
    mv a0, s2
    mv a1, s3
    call quic_vlen
    bnez a0, 2f
    ld t0, -8(s3)
    li t1, 0x12345678
    bne t0, t1, 2f
    ld t0, 8(s3)
    bne t0, t1, 2f
    ld t0, 0(s3)
    ld t1, 8(s1)
    bne t0, t1, 2f
    ld t0, 0(s2)
    ld t1, 0(s1)
    bne t0, t1, 2f
    addi s1, s1, 16
    addi s4, s4, -1
    bnez s4, 1b
    li a0, 0
    j 3f
2:  li a0, 1
3:  li a7, 93
    ecall
.data
.p2align 3
cases:
.quad 0, 1, 63, 1, 64, 2, 16383, 2, 16384, 4, 1073741823, 4, 1073741824, 8, 4611686018427387903, 8
input: .zero 8
before: .quad 0x12345678
output: .zero 8
after: .quad 0x12345678
