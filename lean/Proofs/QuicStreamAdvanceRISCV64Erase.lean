import Proofs.QuicStreamAdvanceRISCV64DeleteLog
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


structure RemovalReady (a : Invocation) (d : Load .linuxRV) (s : RAMMachine) (n : Nat) : Prop where
  ctl : Control a s
  pc : s.regs.get? .PC = some d.actualEntry
  ret : s.regs.get? .x1 = some (Remove.returnPC d)
  arg : s.regs.get? .x10 = some (listAddress a)
  req : s.regs.get? .x11 = some (slot (buffers a) 16)
  avail : Scratch s
  cap : (R.capacity (removeContext a d s)).toNat = 6
  idx : (R.index (removeContext a d s)).toNat = 0
  count : (R.count (removeContext a d s)).toNat = n

theorem eraseHead (e : Loaded l a) (srv : Services a d) {n : Nat}
    (k : RemovalReady a d s n) :
    ∃ t es, Segment a d es s t ∧ DeleteLog .linuxRV (buffers a) (streamKey a) n es ∧
      t.regs.get? .PC = some (Remove.returnPC d) ∧ Scratch t ∧ Control a t ∧
      stateBytes (bytes a t) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes a s) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have en := admit e srv k.ctl k.pc k.ret k.arg k.req k.avail k.cap
  obtain ⟨t,run,pc,rest⟩ := resume e srv k.ctl en k.cap k.idx
  let es := (R.callTrace (removeContext a d s)).map (removeEvent d.actualEntry)
  refine ⟨t,es,⟨fun _ => rest.1,?_,?_⟩,?_,pc,rest⟩
  · exact .remove (inputs a d s) en run rfl pc
  · intro ev mem
    obtain ⟨raw,member,rfl⟩ := List.mem_map.mp mem
    exact removeAllowed e srv en k.cap run member
  · refine ⟨removeContext a d s,(remove_pos e srv).2.1,rfl,request_addr (buffers a),k.count,k.cap,k.idx,?_⟩
    unfold es
    rw [← (remove_pos e srv).2.1]

end Quic.StreamAdvance.RISCV64
