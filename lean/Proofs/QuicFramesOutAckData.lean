import Proofs.QuicFramesOutPendingLayout
import Proofs.QuicFramesOutAckDecision
import Expected.QuicAckFrameData

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.HeapAlloc (readLE)
open Quic.StreamDropRx (readLE_bound)
variable {w : Word} {f : AckFrame.Interval} {rs : List AckFrame.Interval}

def ackBuffers (p : Profile) (b : Buffers) (r : Address) : AckFrame.Registered.Buffers :=
  ⟨b.child .ack,b.output,scratchAt p b 0,childSP p b,r,b.sprec,scratchAt p b 24,
    fun _ => b.child .varint⟩

def ackJob (b : Buffers) (f : AckFrame.Interval) (rs : List AckFrame.Interval) : AckFrame.Input :=
  ⟨b.start,b.now,b.space,b.received,f,rs⟩

def ackSlots (p : Profile) (b : Buffers) (xs : List (Nat × Address)) :=
  (sharedOffset p+16,BitVec.ofNat 64 b.space)::
  (sharedOffset p+8,BitVec.ofNat 64 b.now)::
  (sharedOffset p,BitVec.ofNat 64 b.start)::xs

theorem leAt (m : Bytes) (v : Address) : readLE m v.toNat 8 = (wordAt m v).toNat := by
  rw [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show readLE m v.toNat 8 < 2^64 from
    readLE_bound _ _ _)]

theorem Installed.spaceField (bank : Installed p b m t slots) (g : Geometry p b)
    (view : Views w m) {i : Nat} (fit : i+8 ≤ 496) :
    readLE t (b.sprec.toNat+i) 8 = (w (address b.sprec i)).toNat := by
  have valid := subvalid g.state g.spaceRange
  have eq : (address b.sprec i).toNat = b.sprec.toNat+i := offset_nat valid fit (by decide)
  have hit := g.spaceRead fit
  rw [← eq,leAt,view (address b.sprec i) (subvalid g.state hit)]
  exact congrArg BitVec.toNat (bank.arenaWord g hit)

theorem Installed.sharedField (bank : Installed p b m t slots) (g : Geometry p b)
    {i v : Nat} (small : v < 2^64) (fit : i ≤ 88)
    (mem : (sharedOffset p+i,BitVec.ofNat 64 v) ∈ slots) :
    readLE t ((scratchAt p b 0).toNat+i) 8 = v := by
  have loc : (scratchAt p b 0).toNat+i = (scratchAt p b i).toNat := by
    rw [g.sharedNat fit,g.sharedNat (by decide)]
    omega
  rw [loc,leAt,scratchAt,bank.value _ _ mem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem Installed.ackInputs (bank : Installed p b m t (ackSlots p b slots))
    (g : Geometry p b) (view : Views w m) (fields : Inputs b w)
    (shape : b.ranges = f::rs) (r : Address) :
    AckFrame.Registered.Inputs (ackBuffers p b r) t (ackJob b f rs) := by
  have valid := g.ranges f rs shape
  refine ⟨valid,?_,?_,?_,?_,?_,?_⟩
  · exact bank.sharedField g (i := 0) (v := b.start) (by have := g.start;omega)
      (by decide) (by simp [ackSlots])
  · exact bank.sharedField g (i := 8) (v := b.now) g.now (by decide) (by simp [ackSlots])
  · exact bank.sharedField g (i := 16) (v := b.space) (by have := g.space;omega)
      (by decide) (by simp [ackSlots])
  · exact (bank.spaceField g view (i := 32) (by decide)).trans fields.received
  · exact (bank.spaceField g view (i := 72) (by decide)).trans
      (fields.nranges.trans (congrArg List.length shape))
  · intro i range hit
    change (f::rs)[i]? = some range at hit
    have hi : i < (f::rs).length := (List.getElem?_eq_some_iff.mp hit).choose
    have bound : rs.length ≤ 11 := valid.count
    rw [List.length_cons] at hi
    obtain ⟨lo,top⟩ := fields.ranges i range (by rw [shape];exact hit)
    exact ⟨(bank.spaceField g view (i := 80+16*i) (by omega)).trans lo,
      (bank.spaceField g view (i := 88+16*i) (by omega)).trans top⟩

theorem ackOutput (b : Buffers) : b.limit - 1184 = b.output := BitVec.add_sub_cancel _ _

theorem ackStart (b : Buffers) : b.atByte 0 - b.output = BitVec.ofNat 64 b.start := by
  rw [Buffers.atByte,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero,Buffers.cursor]
  rw [BitVec.add_comm,BitVec.add_sub_cancel]

theorem Installed.ackClock (bank : Installed p b m t slots) (g : Geometry p b)
    (view : Views w m) (fields : Inputs b w) :
    wordAt t (b.arena+208) = BitVec.ofNat 64 b.now := by
  rw [bank.arenaWord g g.clockRead,← view _ (subvalid g.state g.clockRead),
    ← fields.clock,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.FramesOut.Registered
