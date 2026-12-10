/* Exhaustive test of the actual x86-64 quic_get24 object code on Linux.
 * Link against a test copy of quic.o with quic_get24 made global.
 */
.text
.globl _start
_start:
    xor %r12d, %r12d
1:
    mov %r12d, %eax
    mov %al, input+2(%rip)
    shr $8, %eax
    mov %al, input+1(%rip)
    shr $8, %eax
    mov %al, input(%rip)
    movq $-1, output(%rip)
    lea input(%rip), %rdi
    lea output(%rip), %rsi
    call quic_get24
    test %rax, %rax
    jne 2f
    cmp %r12, output(%rip)
    jne 2f
    inc %r12d
    cmp $0x1000000, %r12d
    jne 1b
    xor %edi, %edi
    jmp 3f
2:
    mov $1, %edi
3:
    mov $60, %eax
    syscall
.data
.p2align 3
input: .zero 8
.p2align 3
output: .zero 8
