import Proofs.QuicDeriveSecretARM64Restore
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u : State} {os : OS}

variable {v : State} {log : Quic.ExpandLabel.ARM64.Trace}

theorem Ready.endCall (r : Ready base s t u) (e : Entry base delta s)
    (h : Resumed base s t) (g : Grants os base s)
    (done : Quic.ExpandLabel.ARM64.Returned os (expandPC base) u log v) :
    Written base s v ∧ reg v 0 = reg s 3+32 ∧
      Post (bottom s) 1504 (pointers s) (count s) s.mem.read8 v.mem.read8 := by
  obtain ⟨⟨x,y,_,_,_,exit,_⟩,stable⟩ := done
  obtain ⟨sp,pc,live,ret,_,post⟩ := exit
  have rights := r.entry e g h
  have addr : Quic.ExpandLabel.ARM64.reg u 6 = reg s 3 := congrArg Quic.ExpandLabel.Args.dst r.args
  have len : Quic.ExpandLabel.ARM64.reg u 5 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
  rw [addr,len] at ret
  rw [r.low,r.args,r.mem] at post
  have keep := stable.keep
  rw [r.mem] at keep
  refine ⟨⟨pc.trans r.link,sp.trans r.sp,live,h.keep.trans keep,?_,?_⟩,ret,
    commit e.inputs (h.hashed e) (by decide) post⟩
  · apply keptImage e
    intro a fr o dst
    have old := stable.clearRead rights (r.clear e a fr dst)
    rw [r.mem] at old
    exact old.trans (h.cell e _ fr (outsideRegion e o (by decide)))
  · intro i hi
    let a := offset (stack s) i
    have pos : a.toNat = s.sp.toNat-96+i := slotNat e hi
    have room := e.room
    have safe : Quic.ExpandLabel.ARM64.free u a := by
      unfold Quic.ExpandLabel.ARM64.free Quic.ExpandLabel.ARM64.stackFree
      rw [r.sp,stackNat e,addr,len]
      refine ⟨.inr (by omega),?_⟩
      intro bad
      exact e.inputs.spans.output.apart a bad (by
        unfold within
        rw [bottomNat e]
        omega)
    have old := stable.clearRead rights safe
    rw [r.mem] at old
    refine old.trans (h.frame _ ?_ (outsideRegion e ?_ (by decide)))
    · unfold childFree;omega
    · unfold other;have := e.separate;omega

end Quic.DeriveSecret.ARM64
