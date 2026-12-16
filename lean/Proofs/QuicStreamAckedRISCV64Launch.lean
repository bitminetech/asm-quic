import Proofs.QuicStreamAckedRISCV64LinkMem
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Launched (a : Invocation) (k : Site) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) k)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) k)
  scratch : Scratch s
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)

structure Inserting (a : Invocation) (b : Bool) (s : RAMMachine) (r : Interval) : Prop
    extends Launched a (addSite b) s where
  state : HasWord s 9 (buffers a).state
  ptr : HasWord s 8 (streamPtr a)
  start : HasWord s 19 r.start
  stop : HasWord s 20 r.stop
  listArg : HasWord s 10 (streamPtr a + 200)
  reqArg : HasWord s 11 ((buffers a).arg .linuxRV)
  packet : Packed (buffers a) (bytes a s) (input a).incoming 6

theorem launch_keeps (p : Buffers) (k : Site) (s : RAMMachine) (r : Register)
    (pc : r ≠ .PC) (ra : r ≠ .x1) (next : r ≠ .nextPC) :
    (launch p k s).regs.get? r = s.regs.get? r := by
  simp only [launch,callStep,stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,
    read_put_other _ _ _ _ next]

theorem launch_word (p : Buffers) (k : Site) {i : Nat} {v : Address}
    (h : HasWord s i v) (pc : xreg i ≠ .PC) (ra : xreg i ≠ .x1) (next : xreg i ≠ .nextPC) :
    HasWord (launch p k s) i v := by
  unfold HasWord
  rw [launch_keeps _ _ _ _ pc ra next]
  exact h

theorem dest_aligned (e : Loaded l a) (k : Site) :
    Sail.BitVec.access (childEntry (buffers a) k) 0 = 0#1 := by
  unfold childEntry
  rw [buffer_entry e]
  exact address_aligned e _ (by cases k <;> decide)

theorem launch_scratch (p : Buffers) (k : Site) (h : Scratch s) : Scratch (launch p k s) :=
  (((h.putReg _ _).putReg _ _).putReg _ _).putReg _ _

theorem launch_site (e : Loaded l a) (h : Control a s)
    (k : Site) (pc : Located a s (callOffset k)) :
    let t := launch (buffers a) k s
    Scratch s →
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ Launched a k t ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  intro t scratch
  obtain ⟨run,f⟩ := launch_run e h k pc (dest_aligned e k)
  refine ⟨run,⟨read_put _ _ _,launch_word p k h.sp (by decide) (by decide) (by decide),?_,
    launch_scratch p k scratch,f,h.saved,h.writes⟩,fun _ _ => rfl⟩
  change t.regs.get? .x1 = some (linkPC p k)
  unfold t launch callStep
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),read_put]
  rfl

theorem launch_insert (e : Loaded l a)
    (b : Bool) {r : Interval} (h : AddArgs a s (callOffset (addSite b)) r) :
    let t := launch (buffers a) (addSite b) s
    Steps (buffers a).entry [callEvent (buffers a) (addSite b)] s t ∧ Inserting a b t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨run,entered,view⟩ := launch_site e h.toControl _ h.pc h.scratch
  refine ⟨run,⟨entered,?_,?_,?_,?_,?_,?_,h.packet⟩,view⟩
  · exact launch_word _ _ h.state (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.ptr (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.start (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.stop (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.listArg (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.reqArg (by decide) (by decide) (by decide)

end Quic.StreamAcked.RISCV64
