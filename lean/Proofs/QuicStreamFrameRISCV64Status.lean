import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64StatusSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

def statusLog (b : Buffers) : List Event :=
  [⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩]

theorem statusScope (e : Loaded l a) : Scoped .linuxRV a.b (statusLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 424;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  exact .empty


variable {fit : representable a.b.q} {es : ReaderLog}

structure CheckedReader (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) (code : Address) : Prop where
  exitAt : ExitAt l a t (if code = 0 then 236 else 390)
  memory : ∃ prior, Setup .linuxRV a.b fit (bytes a a.initial) prior (saved a.initial) (stagedReader a.b.q fit) ∧
    LengthPair .linuxRV a.b fit prior ∧
    ReaderEffect a.b fit (bytes a a.initial) prior (bytes a t) code
  arena : HasWord t 25 a.b.arena
  stream : HasWord t 18 a.b.stream
  request : HasWord t 20 a.b.request
  packet : HasWord t 21 a.b.packet
  output : HasWord t 19 a.b.output
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)

theorem checkReader (e : Loaded l a) (res : ReturnedReader l a fit s es) :
    ∃ t, Path engine .linuxRV a.b (statusLog a.b) s t ∧ CheckedReader l a fit t (reg s .x10) := by
  have h := res.exitAt
  have branch := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 390) (by decide +kernel)
    (inst234 s (e.controls _ h.pc.frame).2.1) .ne 156 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    res.status rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [statusLog,e.located.entry]
  by_cases zero : reg s .x10 = 0
  · simp only [Quic.HeapFree.RISCV64.Condition.holds,zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at branch
    refine ⟨_,branch.1.path,?_,res.memory,res.arena.skip,res.stream.skip,res.request.skip,res.packet.skip,res.output.skip,res.report.skip,res.count.skip,res.total.skip⟩
    rw [if_pos zero]
    exact ⟨branch.2.reset,h.sp.skip,h.bank⟩
  · simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true zero,if_true] at branch
    refine ⟨_,branch.1.path,?_,res.memory,res.arena.jump,res.stream.jump,res.request.jump,res.packet.jump,res.output.jump,res.report.jump,res.count.jump,res.total.jump⟩
    rw [if_neg zero]
    exact ⟨branch.2.reset,h.sp.jump,h.bank⟩

end Quic.StreamFrame.RISCV64
