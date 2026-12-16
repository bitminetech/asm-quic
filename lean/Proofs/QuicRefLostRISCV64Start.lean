import Proofs.QuicRefLostRISCV64Find
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




structure Launched (a : Invocation) (k : Site) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) k)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) k)
  scratch : Scratch s
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)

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
    (k : Site) (pc : AtSite a s (callOffset k)) :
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


structure FindStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .find s where
  state : HasWord s 10 ((buffers a).state)
  arg : HasWord s 11 ((buffers a).request)
  base : HasWord s 9 ((buffers a).state)
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  out : HasWord s 12 ((buffers a).arg .linuxRV)

theorem find_start (e : Loaded l a) (h : FindReady a s) :
    let t := launch (buffers a) .find s
    Steps (buffers a).entry [callEvent (buffers a) .find] s t ∧ FindStart a t := by
  obtain ⟨run,entered,_⟩ := launch_site e h.toControl _ h.pc h.scratch
  exact ⟨run,entered,
    launch_word _ _ h.state (by decide) (by decide) (by decide),
    launch_word _ _ h.arg (by decide) (by decide) (by decide),
    launch_word _ _ h.base (by decide) (by decide) (by decide),
    launch_word _ _ h.refPtr (by decide) (by decide) (by decide), h.stack,
    launch_word _ _ h.out (by decide) (by decide) (by decide)⟩

def prefixTrace (p : Buffers) (ref : Address) (k : UInt8) :=
  openTrace p ref k ++ [findSetup p] ++ [callEvent p .find]

theorem prefix_run (e : Loaded l a)
    (scratch : Scratch a.initial)
    {mask : Address} (tracked : route (tag a) = .lookup mask) :
    ∃ t, Steps (buffers a).entry (prefixTrace (buffers a) (frameRef a) (tag a)) a.initial t ∧
      FindStart a t ∧ HasWord t 19 mask := by
  obtain ⟨s,run,arrived⟩ := dispatch tracked e scratch
  change Testing a s 176 ∧ HasWord s 19 mask at arrived
  obtain ⟨h,bits⟩ := arrived
  obtain ⟨u,step,ready,held⟩ := find_ready e h.toGate bits h.pc
  obtain ⟨call,start⟩ := find_start e ready
  exact ⟨_,(run.append step).append call,start,launch_word _ _ held (by decide) (by decide) (by decide)⟩

end Quic.RefLost.RISCV64
