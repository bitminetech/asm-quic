import Proofs.QuicAppFramesWriterLink
import Proofs.QuicAppFramesWriterStep
import Proofs.QuicAppFramesRISCV64WriterUnique
import Proofs.QuicAppFramesRISCV64ThroughIndex
import Proofs.QuicAppFramesRISCV64WriterBounds
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
open Quic.StreamOut.Registered (regionByte)

variable {layout : WriterMap .linuxRV} {job : Stream} {m : Bytes}
    {slots : List (Nat × Address)} {xs : List Slot}

structure AtWriter (a : Invocation) (m : Bytes) (q : Quic.AppFrames.State) (job : Stream)
    (slots : List (Nat × Address)) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (requestWords .linuxRV a.b q job ++ slots)
  pc : s.regs.get? .PC = some (a.b.child .stream)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (resume a.b .stream)
  arena : s.regs.get? .x10 = some (a.b.arena)
  request : s.regs.get? .x11 = some (localPtr .linuxRV a.b (writerOffset .linuxRV))
  packet : s.regs.get? .x12 = some (a.b.packet)
  output : s.regs.get? .x13 = some (alignedOutput a.b q.wire.length)
  report : s.regs.get? .x14 = some (localPtr .linuxRV a.b (writerOffset .linuxRV + 40))

theorem AtWriter.kept (h : AtWriter a m q job slots s)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q (StreamSlot job :: xs)) :
    DataKeep .linuxRV a.b (bytes a a.initial) (bytes a s) :=
  fun v ok => (h.bank.outside v ok.2.2.2.2).trans (data.keep v ok)

theorem AtWriter.granted (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring) (data : DataView .linuxRV a.b (bytes a a.initial) m q (StreamSlot job :: xs))
    (hx : StreamSlot job ∈ a.b.slots) :
    StreamOut.RISCV64.Loaded (a.calls (writerSite .linuxRV)) (writerGuest a layout q job s) := by
  have g := e.geometry
  have room := data.room
  have geom := g.writerGeometry e.incoming.1 e.located e.link z.text room data.within.count hx
  have prior : Views (fun v => mappedBytes (mapping a a.initial) v 8) (bytes a a.initial) := fun _ ok => mappedWord ok rfl
  have now : Views (fun v => mappedBytes (mapping a s) v 8) (bytes a s) := fun _ ok => mappedWord ok rfl
  have fields := h.bank.writerInputs g now hx data a.calls layout
  have loans := e.ownership.transfer (calls := a.calls) (layout := layout) (s := q) g prior now
    (g.stableArena (h.kept data)) hx
  have ret : resume a.b .stream = continuation (a.calls (writerSite .linuxRV)) := resume_eq e _
  have loc := writerLocation e.located layout z.text q job
  refine ⟨rfl,z.text.link,loc,geom,h.pc,h.sp,h.link.trans (congrArg some ret),h.arena,
    h.request,h.packet,h.output,h.report,fields,loans,?_,?_,z.aligned,?_,?_,z.executable,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun r mem => h.frame.present r mem (e.registers r mem)
  · apply g.writerLink e.incoming.1 e.located e.link _ _ room
    · intro i hi
      have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
        regionByte (i := i) g.code hi
      have same := h.frame.ram _ (e.protectedCode _ (.inl hit))
      change mappedRead a.physical s (a.b.entry + BitVec.ofNat 64 i) = _
      rw [mappedRead,← same]
      exact e.wrapper i hi
    · intro addr n hit i hi
      exact e.executable _ (offset_in g.code hit hi)
  · change Sail.BitVec.access (continuation (a.calls (writerSite .linuxRV))) 0 = 0#1
    rw [← ret,resume,e.located.entry]
    exact address_aligned e 726 (by decide)
  · intro i hi
    have live : (writerText .linuxRV a.b).Contains (a.b.child .stream + BitVec.ofNat 64 i) :=
      regionByte (i := i) z.text.valid hi
    have eq := h.kept data _ (z.text.stable _ live)
    simp only [bytes,mappedBytesView,BitVec.isLt,if_true,BitVec.ofNat_toNat] at eq
    exact (congrArg UInt8.toBitVec eq).trans (z.image i hi)
  · exact fun _ hit => e.readable _ (g.writerReadable hit)
  · exact fun _ hit => writerProtected (layout := layout) (q := q) (job := job) hit
  · exact fun _ next => e.live _ (writerPlatform h.frame next)
  · exact fun _ same => e.translation _ (fun r no => (h.frame.regs r no).trans (same r no))
  · exact fun v x n ok => e.writeInjective v x n (writerStore g hx room ok)
  · exact fun v n ok => e.writeLinear v n (writerStore g hx room ok)
  · exact fun _ _ ok => writerApart e hx room geom ok
  · exact fun _ next v n ok => e.reads _ (writerPlatform h.frame next) v n
      ⟨ok.1,ok.2.1,g.writerReads ok.2.2⟩
  · exact fun _ next v n ok => e.stores _ (writerPlatform h.frame next) v n (writerStore g hx room ok)
  · exact fun _ next v ok => e.words _ (writerPlatform h.frame next) v (writerStore g hx room ok)
  · exact fun _ next v ok => e.byteStores _ (writerPlatform h.frame next) v (writerStore g hx room ok)
  · exact fun _ next => z.fetch _ (writerPlatform h.frame next)

end Quic.AppFrames.RISCV64
