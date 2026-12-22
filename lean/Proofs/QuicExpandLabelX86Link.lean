import Proofs.QuicExpandLabelX86Context

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

open Quic.HkdfExtract.X86_64 (Images)
open Crypto.HMACSHA256.X86_64 (routineAddress shaAddress localBodies)
open Crypto.HKDFSHA256.X86_64 (expand)

def callee (os : OS) (base : Val) := routineAddress (hmacPC (win os) base) expand

theorem call419 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+419)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 864) :
    Path base t [⟨base+419,5,[(.write,spot s 864-8,8)]⟩]
      (invoke s t (callee os base) (base+424)) := by
  have can : canonical (callee os base) = true := by
    apply e.area.textValid
    left
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide +kernel)⟩
  have ret : t.rip+5#64 = base+424 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+424+(if win os then (-42232 : Val) else 75560) = callee os base := by
    change _ = hmacPC (win os) base + 288#64
    cases os <;> simp [win,hmacPC,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have p := one (s:=t) (off:=419) (h.code e) (by decide +kernel) pc live (dec419 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem Fixed.crypto (f : Fixed s m) (e : Entry os base s) : Images (hmacPC (win os) base) m := by
  constructor
  · intro i hi
    exact (f.same e (e.off.mp (e.shaFree i hi).1)).trans (e.crypto.sha i hi)
  · intro r hr i hi
    exact (f.same e (e.off.mp (e.bodiesFree r hr i hi).1)).trans (e.crypto.bodies r hr i hi)

end Quic.ExpandLabel.X86_64
