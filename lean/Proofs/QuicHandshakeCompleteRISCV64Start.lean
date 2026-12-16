import Proofs.QuicHandshakeCompleteLoans
import Proofs.QuicHandshakeCompleteRISCV64Boot
import Proofs.QuicHandshakeCompleteGeometry

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def callEvent (p : Buffers) (k : Site) : Event := event p (callOffset k)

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
  obtain ⟨path,arrived,f⟩ := launch_run e h.fixed.1 k pc (dest_aligned e k)
  have obs : observe (address p.entry (callOffset k)) (callOffset k) s = callEvent p k := by
    cases k <;> rfl
  rw [obs] at path
  refine ⟨path,⟨arrived,launch_word p k h.sp (by decide) (by decide) (by decide),?_,
    launch_scratch p k scratch,⟨f,launch_word p k h.fixed.2.1 (by decide) (by decide) (by decide),
    launch_word p k h.fixed.2.2.1 (by decide) (by decide) (by decide),
    launch_word p k h.fixed.2.2.2 (by decide) (by decide) (by decide)⟩,h.saved,h.writes⟩,fun _ _ => rfl⟩
  change t.regs.get? .x1 = some (linkPC p k)
  unfold t launch callStep
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),read_put]
  cases k <;> rfl

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.HandshakeComplete.Machine.RISCV64
