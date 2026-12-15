import Requirements.QuicShellSockaddr

namespace Quic.ShellInit

open Quic.ShellSockaddr (Address Span Within Apart)

/-- ShellContext in include/quic.inc and docs/reference/shell.md. The caller owns
the storage and has no live descriptors or pending operations in this context. -/
def required : Nat := 16 + 4 * 40

def result (extent : Nat) : Address := if extent < required then 1 else 0

def Count (ctx : Address) := Within (ctx + 8) 8

structure Region (ctx : Address) (extent : Nat) (code : Address) (codeSize : Nat)
    (frame : Address) (stackBytes : Nat) : Prop where
  header : 8 ≤ extent
  aligned : Span ctx extent
  stack : Span frame stackBytes
  separate : Apart ctx extent frame stackBytes
  codeCtx : Apart ctx extent code codeSize
  codeStack : Apart frame stackBytes code codeSize

abbrev MemoryView := Address → BitVec 8

/-- Count is the only initialized payload. Other bytes retain their values and
the four inactive socket slots are never read during initialization. -/
def Written (extent : Nat) (ctx : Address) (after : MemoryView) :=
  required ≤ extent → ∀ i : Fin 8, after (ctx + 8 + BitVec.ofNat 64 i.val) = 0

def Frame (extent : Nat) (ctx : Address) (stack : Address) (bytes : Nat)
    (before after : MemoryView) :=
  ∀ p, ¬ Within stack bytes p → (required ≤ extent → ¬ Count ctx p) → after p = before p

end Quic.ShellInit
