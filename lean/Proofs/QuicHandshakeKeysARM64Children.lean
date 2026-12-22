import Proofs.QuicHandshakeKeysARM64Resident
namespace Quic.HandshakeKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}

theorem Resident.align (h : Resident base s t) (e : Entry base s) :
    t.spAligned = true := by simpa [State.spAligned,h.sp] using e.innerAligned

theorem samePointers (pub : Public s x) (base : Address) : pointers base s = pointers base x := by
  obtain ⟨sp,c,_,block,_,_⟩ := pub
  simp only [pointers,c,block]

structure Ready (base : Address) (s t : State) (d : Side) (ra : Address) : Prop extends Resident base s t where
  pc : t.pc = secretPC base
  link : reg t 30 = ra
  args : Quic.DeriveSecret.ARM64.pointers t = derive (pointers base s) d

theorem Ready.entry (r : Ready base s t d ra) (e : Entry base s) (g : Grants os base delta s) :
    Quic.DeriveSecret.ARM64.Entry (secretPC base) delta t ∧
      Quic.DeriveSecret.ARM64.Grants os (secretPC base) t := by
  obtain ⟨b,grant⟩ := g.secrets t r.available d r.args
  refine ⟨⟨r.pc,r.live,r.align e,?_,?_,b.codeEnd,b.code,b.codeFree,b.readStack,b.writeStack,?_,
    b.outFree,b.hash,b.hashFree,b.shaFree⟩,grant⟩
  · rw [r.sp,stackNat e];have := e.room;omega
  · change t.sp.toNat ≤ (tls t).toNat ∨ (tls t).toNat+8168 ≤ t.sp.toNat-1504
    rw [r.block,r.sp,stackNat e]
    have := e.room
    have := e.separate
    omega
  · rw [Quic.DeriveSecret.ARM64.bottom,r.sp,r.args]
    exact e.inputs.secrets (smaller e (n:=1504) (by decide)) d

theorem Ready.visible (r : Ready base s t d ra) (q : Ready base x y d ra)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.DeriveSecret.ARM64.Public t y := by
  have ⟨sp,_,_,block,size,_⟩ := pub
  refine ⟨?_,r.block.trans (block.trans q.block.symm),r.link.trans q.link.symm,
    (r.countEq e).trans (size.trans (q.countEq f).symm),?_⟩
  · rw [r.sp,q.sp,stack,stack,sp]
  · rw [r.args,q.args,samePointers pub]

def AfterSecret (base : Address) (s t u : State) (d : Side) (ra : Address) :=
  Resident base s u ∧ u.pc = ra ∧
    Quic.DeriveSecret.Post (stack s-1504) 1504 (derive (pointers base s) d)
      (count s) t.mem.read8 u.mem.read8

theorem Ready.finish (r : Ready base s t d ra) (e : Entry base s) {log}
    (run : Quic.DeriveSecret.ARM64.RunTo os (secretPC base) delta t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.DeriveSecret.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    AfterSecret base s t u d ra := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,regs,post⟩ := run
  have len : Quic.DeriveSecret.ARM64.count t = count s := r.countEq e
  rw [Quic.DeriveSecret.ARM64.bottom,r.sp,r.args,len] at post
  refine ⟨r.advance e sp live regs keep ?_,pc.trans r.link,post⟩
  intro a far w
  apply cells
  refine ⟨?_,?_,?_⟩
  · unfold Quic.DeriveSecret.ARM64.free
    rw [r.sp,stackNat e]
    unfold above at far
    omega
  · rintro ⟨i,hi,eq⟩
    apply w
    left;left;left
    have b := hashByte e.inputs i hi
    change a = offset (tls t) _ at eq
    rw [r.block] at eq
    rw [eq]
    exact b
  · have addr : reg t 3 = buffer (pointers base s) d := congrArg Quic.DeriveSecret.Args.dst r.args
    rw [show Quic.DeriveSecret.ARM64.reg t 3 = _ from addr]
    intro z
    apply w
    left;left;right
    have := slotLoc e.inputs d
    have := slotBounds d
    have := (locations e.inputs).secret
    unfold within at *
    omega

theorem secretPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base delta s) (j : Grants os base delta x) (pub : Public s x)
    (r : Ready base s t d ra) (q : Ready base x y d ra) :
    ∃ log u v, Secret os base delta t u log ∧ Secret os base delta y v log ∧
      AfterSecret base s t u d ra ∧ AfterSecret base x y v d ra := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi,wc⟩,⟨v,z,zi,zc⟩⟩ := Quic.DeriveSecret.ARM64.equalSustained os
    (secretPC base) delta t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi wc,q.finish f z zi zc⟩

end Quic.HandshakeKeys.ARM64
