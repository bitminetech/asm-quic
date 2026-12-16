import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCGate
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

structure PCStart (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) .persistent)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) .persistent)
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)
  reduced : Reduced a.input (arena a s)
  span : getLocal (buffers a) (bytes a s) 48 = (spanWord a.input.x)
  conn : HasWord s 10 (connection a)
  arg : HasWord s 11 (slot (buffers a) 176)

def pcSetup (p : Buffers) : List Event :=
  [event p 472,event p 474] ++ [callEvent p .persistent]

theorem pc_start (e : Loaded l a) (h : PCFrame a s 472) :
    ∃ t, Steps (buffers a).entry (pcSetup (buffers a)) s t ∧ PCStart a t := by
  let p := buffers a
  have pc : At (a := a) l s 472 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 472 s 10 (connection a)
  have move := move_reg (src := 9) (dst := 10) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr rfl
  have cu : At (a := a) l u 474 := move.2
  let t := regStep l.actualEntry 474 u 11 (frame p + 176)
  have su : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have arg := one_addi (src := 2) (dst := 11) e cu (by decide) (by decide) (by decide)
    (frame p) su 176 rfl
  have ct : Control a t := ⟨regStep_keeps su (by decide) (by decide) (by decide),arg.2.frame,h.saved,h.writes⟩
  have pct : AtSite a t (callOffset .persistent) := by unfold AtSite;rw [buffer_entry e];exact arg.2.pc
  obtain ⟨call,f⟩ := launch_run e ct .persistent pct (dest_aligned e .persistent)
  have path : Steps p.entry [event p 472,event p 474] s t := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact move.1.append arg.1
  have conn : HasWord u 10 (connection a) := word_set (by decide) _
  have inp : HasWord t 11 (frame p+176) := word_set (by decide) _
  refine ⟨_,path.append call,read_put _ _ _,
    launch_word p .persistent ct.sp (by decide) (by decide) (by decide),?_,f,h.saved,h.writes,h.reduced,h.span,
    launch_word p .persistent (regStep_keeps conn (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .persistent inp (by decide) (by decide) (by decide)⟩
  change (launch p .persistent t).regs.get? .x1 = some (linkPC p .persistent)
  unfold launch callStep
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),read_put]
  rfl

end Quic.DetectLoss.Machine.RISCV64
