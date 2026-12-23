import Proofs.QuicInitialInstallArea
import Expected.QuicInitialInstallX86Grants
import Proofs.QuicInitialInstallX86Launch
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

open Quic.ExpandLabel (collect_eq)

theorem Issued.low (h : Issued base s t) : Quic.InitialDerive.X86_64.bottom t = bottom s := by
  unfold Quic.InitialDerive.X86_64.bottom
  rw [h.sp];unfold spot atByte;bv_omega

theorem Issued.args (h : Issued base s t) : Quic.InitialDerive.X86_64.pointers (childPC base) t = child (pointers base s) (spot s 1968) := by
  unfold Quic.InitialDerive.X86_64.pointers pointers child
  rw [h.dst,h.cid]

theorem Issued.length (h : Issued base s t) (e : Entry os base s) : Quic.InitialDerive.X86_64.count t = count s := by
  unfold Quic.InitialDerive.X86_64.count count
  rw [h.cid]
  apply congrArg BitVec.toNat
  apply read_word_unchanged
  intro j hj
  exact h.fixed.same e (e.buffers.cid.away (show j < 32 by omega))

theorem Issued.free (h : Issued base s t) (e : Entry os base s) (away : stackFree s a) :
    Quic.InitialDerive.X86_64.stackFree t a := by
  have := e.stackLower
  have sp : t.regs.rsp.toNat = s.regs.rsp.toNat - 208 := by
    rw [h.sp,spot,e.stack.index (by decide),e.low];omega
  unfold stackFree outside at away
  unfold Quic.InitialDerive.X86_64.stackFree outside
  omega

theorem Issued.entry (h : Issued base s t) (e : Entry os base s) (g : Grants os base s)
    (ok : count s ≤ 20) : Quic.InitialDerive.X86_64.Entry os (childPC base) t ∧ Quic.InitialDerive.X86_64.Grants os (childPC base) t := by
  have av : Available s t := ⟨h.sp,h.dst,h.cid,fun _ => h.fixed.same e⟩
  have := e.stackLower
  have := e.stackUpper
  have sp : t.regs.rsp.toNat = s.regs.rsp.toNat - 208 := by
    rw [h.sp,spot,e.stack.index (by decide),e.low];omega
  refine ⟨⟨h.pc,h.live,h.df,g.childEnd,?_,?_,g.childValid,?_,by omega,by omega,?_,?_,?_,?_,
    e.poolAligned,?_,?_,by rw [h.length e];exact ok,?_,e.poolValid,?_⟩,g.resources t av⟩
  · intro i hi
    have bound : i < 429 := by
      have len : (Quic.InitialDerive.Registered.x86Image (win os)).length = 429 := by cases os <;> decide +kernel
      rwa [len] at hi
    exact (h.fixed.same e (e.off.mp (g.childFree i bound).1)).trans (g.childCode _ hi)
  · intro i hi
    refine ⟨h.free e (g.childFree i hi).1,?_⟩
    rw [h.dst];exact fun hit => e.off.mp (g.childFree i hi).1 (Quic.InitialDerive.inStack e.stack (i:=1968) (j:=96) (by decide) _ hit)
  · rw [h.ret]
    exact e.codeValid 30 (by decide)
  · rw [h.low]
    exact ⟨by have := e.stack.fits;omega,e.stack.aligned⟩
  · exact fun _ hit => e.stackValid _ (fun away => hit (h.free e away))
  · rw [h.low,h.args]
    exact e.buffers.childArea e.stack (by decide) (by decide)
  · refine Eq.trans (collect_eq ?_) e.literal
    intro i hi
    exact h.fixed.same e (e.buffers.pool.away hi)
  · rw [h.cid];exact e.cidAligned
  · rw [h.dst];exact e.stack.mod8 (by decide) (by decide)
  · rw [h.cid];exact e.cidValid
  · rw [h.dst]
    intro i hi
    apply e.stackValid
    intro away
    apply e.off.mp away
    rw [spot,plus]
    exact e.stack.absolute (by omega)

#print axioms Issued.entry
end Quic.InitialInstall.X86_64
