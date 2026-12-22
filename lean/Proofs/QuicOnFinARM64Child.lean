import Proofs.QuicOnFinARM64Start
import Proofs.QuicFinMessageARM64Bridge
import Expected.QuicOnFinARM64Supply
namespace Quic.OnFin.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

theorem Launch.low (h : Launch base s t) : Quic.FinishedMac.ARM64.bottom t = bottom s := by
  rw [Quic.FinishedMac.ARM64.bottom,h.sp,work,BitVec.sub_sub];rfl

theorem Launch.args (h : Launch base s t) :
    Quic.FinishedMac.ARM64.pointers (macPC base) t =
    child (pointers base s) (work s) (spot s 1432) (spot s 1488) := by
  have tlsEq : Quic.FinishedMac.ARM64.tls t = tls s := h.tlsPtr
  have sec : Quic.FinishedMac.ARM64.reg t 0 = reg s 2 := h.secret
  have dst : Quic.FinishedMac.ARM64.reg t 1 = work s := h.output
  rw [Quic.FinishedMac.ARM64.pointers,tlsEq,sec,dst,h.low]
  rfl

theorem Launch.length (h : Launch base s t) (e : Entry os base s) :
    Quic.FinishedMac.ARM64.count t = count s := by
  have tlsEq : Quic.FinishedMac.ARM64.tls t = tls s := h.tlsPtr
  rw [Quic.FinishedMac.ARM64.count,tlsEq,count,h.mem,BitVec.add_assoc]
  apply congrArg BitVec.toNat
  apply read64_agrees
  intro i hi
  rw [show tls s+(704+16)+BitVec.ofNat 64 i = atByte (tls s) (720+i) from plus _ 720 i]
  exact offSaves e (e.off.mpr (e.buffers.tls.away (by omega : 720+i < 8168)))

theorem Launch.visible {x y : State} (h : Launch base s t) (g : Launch base x y)
    (e : Entry os base s) (f : Entry os base x) (p : Public s x) :
    Quic.FinishedMac.ARM64.Public t y := by
  refine ⟨?_,h.secret.trans (p.2.2.2.2.1.trans g.secret.symm),h.output.trans ?_,
    h.tlsPtr.trans (p.2.2.2.1.trans g.tlsPtr.symm),
    (h.length e).trans (p.2.2.2.2.2.1.trans (g.length f).symm),h.link.trans g.link.symm⟩
  · rw [h.sp,g.sp,work,work,p.1]
  · exact (congrArg (· - 176) p.1).trans g.output.symm

theorem Launch.entry (h : Launch base s t) (e : Entry os base s) (r : Supply os base delta s) :
    Quic.FinishedMac.ARM64.Entry os (macPC base) t ∧
    Quic.FinishedMac.ARM64.Supply os (macPC base) delta t := by
  have keep := h.stable.keep
  have g := r.loaded t.mem keep.perm (fun a w => h.stable.clearRead e w)
  have lo : t.sp-1792 = bottom s := h.low
  have low := e.room
  have clear {p} (f : free s p) : Quic.FinishedMac.ARM64.free t p := by
    refine ⟨?_,?_,?_⟩
    · rw [Quic.FinishedMac.ARM64.stackFree,h.sp,workNat e]
      have sep := f.1
      unfold stackFree at sep
      omega
    · change ¬within (reg t 20+616) 32 p
      rw [h.tlsPtr]
      exact f.2
    · change ¬within (reg t 1) 32 p
      rw [h.output]
      exact fun w => e.off.mp f.1 (workSub e _ w)
  refine ⟨⟨h.pc,h.live,workAlign e h.sp,?_,?_,g.codeEnd,g.code,fun i hi => clear (g.codeFree i hi),
    g.copyExtent,g.copyLoaded,fun i hi => clear (g.copyFree i hi),?_,?_,?_,?_,?_⟩,
    r.resources t h.sp h.tlsPtr h.secret h.output keep.perm ?_⟩
  · rw [h.sp,workNat e]
    omega
  · rw [h.low,h.args]
    apply e.buffers.narrow (by decide) (workSpace e) (workSub e)
    all_goals
      intro a ha
      rw [within,spot,e.stack.index (by decide)] at ha
      unfold within
      omega
  · rw [lo]
    exact fun i k hi => keep.readable _ _ (e.stackRead i k (by omega))
  · rw [lo]
    exact fun i k hi => (writable keep _ _).trans (e.stackWrite i k (by omega))
  · rw [h.mem]
    refine (Quic.ExpandLabel.collect_eq ?_).trans e.literal
    intro i hi
    exact before e _ (e.buffers.literal.away hi)
  · change (reg t 20).toNat % 8 = 0
    rw [h.tlsPtr]
    exact e.alignedTLS
  · rw [h.length e]
    exact e.length
  · rw [h.mem]
    exact fun a => offSaves e

#print axioms Launch.entry


end Quic.OnFin.ARM64
