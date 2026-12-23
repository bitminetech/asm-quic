import Proofs.QuicUnprotectPreserve
import Proofs.QuicUnprotectX86Launch

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Crypto.Baseline (Authority)
variable {auth : Authority}


theorem ReadyHp.args (h : ReadyHp base s t) : Quic.HpCore.X86_64.pointers t = (pointers s).hp := by
  rw [Quic.HpCore.X86_64.pointers,h.key,h.sample,h.mask]

theorem ReadyHp.low (h : ReadyHp base s t) : Quic.HpCore.X86_64.bottom t = bottom s := by
  rw [Quic.HpCore.X86_64.bottom,h.sp]
  unfold spot atByte
  bv_omega

theorem ReadyHp.retPC (h : ReadyHp base s t) : Quic.HpCore.X86_64.returnPC t = base+163 := by
  rw [Quic.HpCore.X86_64.returnPC,h.sp,h.ret]

theorem Stable.clearRead (f : Stable s m) (e : Entry os base s) (x : free s a) :
    m.read a = s.mem.read a := by
  refine (f a (.inl x)).trans (prologueAway e 6 (by decide) ?_)
  have := x.1
  unfold stackFree outside at this;unfold outside;omega

theorem ReadyHp.bind (h : ReadyHp base s t) (e : Entry os base s) (g : Grants os base s auth) :
    Quic.HpCore.X86_64.Entry os (childPC base) t ∧ Quic.HpCore.X86_64.Grants os (childPC base) t auth := by
  have same := fun a (ha : free s a) => h.stable.clearRead e ha
  have low : t.regs.rsp.toNat = s.regs.rsp.toNat-1728+1616 := by rw [h.sp,e.slot (by decide)]
  have lo := e.stackLower
  have hi := e.stackUpper
  refine ⟨⟨h.pc,h.live,h.df,g.childEnd,?_,?_,g.childValid,?_,by omega,by omega,?_,?_,?_,?_⟩,
    g.resources t ⟨h.sp,h.args,same⟩⟩
  · intro i bound
    have len : i < 153 := by rwa [Quic.HpCore.X86_64.imageLength] at bound
    exact (same _ (g.childFree i len)).trans (g.childCode _ bound)
  · intro i bound
    have f := g.childFree _ bound
    refine ⟨?_,?_⟩
    · have := f.1
      unfold stackFree outside at this
      unfold Quic.HpCore.X86_64.stackFree outside
      omega
    · rw [h.mask]
      exact fun hit => f.2 (e.buffers.maskTouch hit)
  · rw [h.retPC];exact e.codeValid 163 (by decide)
  · have q : (t.regs.rsp-184).toNat = t.regs.rsp.toNat-184 := by
      rw [BitVec.toNat_sub_of_le (show (184:Val).toNat ≤ t.regs.rsp.toNat by
        change 184 ≤ _;omega)];rfl
    have al := e.stackAligned
    constructor <;> rw [q] <;> omega
  · intro a off
    apply e.stackValid
    unfold Quic.HpCore.X86_64.stackFree outside at off
    unfold stackFree outside
    omega
  · rw [h.low,h.args];exact e.buffers.child (by decide)
  · intro b hb i bound
    rw [h.key,h.sample,h.mask] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · change canonical (atByte (atByte s.regs.rdi 32) i) = true
      rw [plus];exact e.keyValid _ (by omega)
    · change canonical (atByte (atByte s.regs.r8 3368) i) = true
      rw [plus];exact e.workValid _ (by omega)
    · change canonical (atByte (atByte s.regs.r8 3384) i) = true
      rw [plus];exact e.workValid _ (by omega)

end Quic.Unprotect.X86_64
