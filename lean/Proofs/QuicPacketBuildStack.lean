import Expected.QuicPacketBuildContract
import Proofs.QuicStreamFreeNested

namespace Quic.PacketBuild.Registered

open Quic.AppFrames.Registered (Slot)
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g


theorem record : b.record.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem datagram : b.datagram.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem wire : b.wire.Valid := by
  have := g.tag
  change b.output.toNat + 1184 ≤ 2^64
  omega
omit g in
theorem wirePart (b : Buffers) : inside b.datagram b.output 1184 := by
  simp only [inside,Buffers.datagram]
  omega
theorem stack : (b.stack p).Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem code : (b.code p).Valid := g.valid _ (by simp [Buffers.regions])
theorem state : b.state.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem tableEnd : b.table ≤ b.q.arena := by
  obtain ⟨_,_,_,_,e,_⟩ := g.table
  exact e

theorem streamEnd {x : Slot} (hx : x ∈ b.slots) :
    b.streamOffset x.index + 352 ≤ b.q.arena := by
  obtain ⟨l,_,size⟩ := g.layout x hx
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  obtain ⟨n,_,bound,pos,_⟩ := g.table
  unfold StreamAt.tableOffset at pos
  have idx := l.indexInTable
  have extent := l.tableExtent
  have heap := l.heapInState
  have small := UInt32.toNat_lt x.index
  simp only [BitVec.toNat_ofNat,StreamAt.stride] at idx extent
  rw [Nat.mod_eq_of_lt (by omega)] at idx extent
  unfold Buffers.streamOffset
  omega

theorem streamNat {x : Slot} (hx : x ∈ b.slots) :
    (b.stream x.index).toNat = b.arena.toNat + b.streamOffset x.index := by
  have := g.streamEnd hx
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  rw [Buffers.stream,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem slot {x : Slot} (hx : x ∈ b.slots) : (b.slot x.index).Valid := by
  have := g.streamEnd hx
  have valid := g.state
  simp only [Region.Valid,Buffers.state,Buffers.slot,g.streamNat hx] at *
  omega

theorem args : b.args.Valid := g.valid _ (by simp [Buffers.regions,Buffers.inputs])

omit g in
theorem scratchStack (p : Profile) (b : Buffers) : inside (b.stack p) (b.stackBase p) (writable p) := by
  simp only [inside, Buffers.stack]
  omega

theorem scratch : (b.scratch p).Valid := subvalid g.stack (scratchStack p b)

theorem connection_nat : b.connection.toNat = b.arena.toNat + b.connOffset := by
  have := g.conn
  have := g.tableEnd
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  rw [Buffers.connection,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem changedInside {r : Region} (mem : r ∈ b.changes) : inside b.state r.base r.size := by
  have := g.connection_nat
  have := g.conn
  have := g.tableEnd
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  simp only [Buffers.changes,Buffers.changed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap] at mem
  have off : (b.sprec).toNat = b.connection.toNat + (344 + 496*b.space) := by
    have := g.space
    rw [Buffers.sprec,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 344 + 496*b.space < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have := g.space
  rcases mem with rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl)|⟨x,hx,field⟩
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [inside,Buffers.state]; omega
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [inside,Buffers.state,BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have endSlot := g.streamEnd hx
    have base := g.streamNat hx
    cases x with
    | unassigned => contradiction
    | assigned q f ls =>
      simp only [Slot.index,Buffers.fields,List.mem_cons,List.not_mem_nil,or_false] at field base endSlot
      rcases field with rfl|rfl|rfl|rfl <;>
        simp [inside,Buffers.state,BitVec.toNat_add] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem protectedRead {r : Region} (mem : r ∈ b.code p :: b.inputs)
    {v} (live : r.Contains v) : untouched p b v :=
  ⟨fun _ changed hit => g.separateReads b.state (by simp [Buffers.exclusive]) _ mem v
     (submem (g.changedInside changed) hit) live,
   fun hit => g.separateReads _ (by simp [Buffers.exclusive]) _ mem v hit live,
   fun hit => g.separateReads b.datagram (by simp [Buffers.exclusive]) _ mem v
     (submem (wirePart b) hit) live,
   fun hit => g.separateReads (b.stack p) (by simp [Buffers.exclusive]) _ mem v
     (submem (scratchStack p b) hit) live⟩

theorem codeProtected {v} (live : (b.code p).Contains v) : untouched p b v :=
  g.protectedRead List.mem_cons_self live

theorem cursor_nat (room : b.start < 1184) :
    b.cursor.toNat = b.output.toNat + b.start := by
  have valid := g.wire
  simp only [Region.Valid,Buffers.wire] at valid
  rw [Buffers.cursor,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem stack_nat : (b.stackBase p).toNat = b.sp.toNat - writable p := by
  have := g.below
  have := BitVec.isLt b.sp
  unfold Buffers.stackBase
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fp_nat : (b.fp p).toNat = b.sp.toNat - frame p := by
  have h := g.below
  unfold writable at h
  unfold Buffers.fp
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem child_nat : (b.stackBase p).toNat = (b.fp p).toNat - depth p := by
  rw [g.stack_nat,g.fp_nat,writable,Nat.sub_sub]

theorem fp_aligned : (b.fp p).toNat % 16 = 0 := by
  have h := g.below
  have := g.stackAlign
  rw [g.fp_nat]
  cases p <;> simp only [writable, frame, depth, FramesOut.Registered.writable, FramesOut.Registered.frame, FramesOut.Registered.depth, AppFrames.Registered.writable, AppFrames.Registered.frame, AppFrames.Registered.depth, StreamOut.Registered.writable, StreamOut.Registered.frame, StreamOut.Registered.depth, StreamFrame.Registered.writable, StreamFrame.Registered.frame, StreamFrame.Registered.depth, Profile.stack] at * <;> omega

theorem child_aligned : (b.stackBase p).toNat % 16 = p.stack := by
  have h := g.below
  have := g.fp_nat
  have := g.fp_aligned
  rw [g.child_nat]
  cases p <;> simp only [writable, frame, depth, FramesOut.Registered.writable, FramesOut.Registered.frame, FramesOut.Registered.depth, AppFrames.Registered.writable, AppFrames.Registered.frame, AppFrames.Registered.depth, StreamOut.Registered.writable, StreamOut.Registered.frame, StreamOut.Registered.depth, StreamFrame.Registered.writable, StreamFrame.Registered.frame, StreamFrame.Registered.depth, Profile.stack] at * <;> omega

theorem frameValid : (Region.mk (b.fp p) (frame p)).Valid := by
  have := g.fp_nat
  have := g.below
  simp only [Region.Valid, writable] at *
  omega

theorem frameWord {off w : Nat} (fit : off + w ≤ frame p) (pos : 0 < w) :
    inside (b.scratch p) (b.fp p + BitVec.ofNat 64 off) w := by
  have eq := offset_nat g.frameValid fit pos
  have lo := g.stack_nat
  have hi := g.fp_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

theorem nested_sp : (b.fp p - BitVec.ofNat 64 p.stack).toNat =
    (b.fp p).toNat - p.stack := by
  have bound := g.below
  have eq := g.fp_nat
  unfold writable depth at bound
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem nested_aligned : (b.fp p - BitVec.ofNat 64 p.stack).toNat % 16 = p.stack := by
  have bound := g.below
  have eq := g.fp_nat
  have align := g.fp_aligned
  unfold writable depth at bound
  rw [g.nested_sp]
  cases p <;> simp only [Profile.stack] at * <;> omega

end Geometry

end Quic.PacketBuild.Registered
