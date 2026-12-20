import Proofs.QuicStreamFrameLocal
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64GateStores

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
variable {t : RAMMachine}

open Quic.StreamFree.Registered (wordAt)

structure AfterGate (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  pc : At (origin := t) (a := a) l t 70
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
    (saved a.initial)
  result : wordAt (bytes a t) (localPtr .linuxRV a.b 120) = decision a.b
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  stream : HasWord t 18 (a.b.stream)
  request : HasWord t 20 (a.b.request)
  packet : HasWord t 21 (a.b.packet)
  output : HasWord t 19 (a.b.output)
  report : HasWord t 23 (a.b.report)
  connection : HasWord t 9 (a.b.connection)
  space : HasWord t 24 (a.b.request + 40)

theorem gateExit (e : Loaded l a) (h : LiveGate a s) (done : GatePost a s t) :
    AfterGate l a t := by
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (saved a.initial).map Prod.fst,
      bodyStart .linuxRV + 128 ≤ d ∨ d+8 ≤ bodyStart .linuxRV + 120 := by
    simp [saved,bodyStart]
  let u := MayElicit.RVImage.afterRing (gateArgs a s)
  let out := localPtr .linuxRV a.b 120
  have wr : canWrite a.b out 8 :=
    ⟨by decide,g.localAlign (off := 120) (by decide) (by decide),g.outWrite⟩
  have valid : out.toNat+8 ≤ 2^64 :=
    subvalid g.scratch (g.frameWord (off := 232) (by decide) (by decide))
  have memory : t.mem = (patch u (a.physical out) 8 (decision a.b)).mem := done.memory
  have stored : bytes a t = written (bytes a u) out (decision a.b) := by
    rw [bytes_mem_congr memory]
    exact store_bytes (s := u) e valid wr (decision a.b)
  obtain ⟨kept,output⟩ := bank.tail.lastWord g fresh stored
  have patchFrame := patch_frame e u out 8 (decision a.b) wr
  obtain ⟨pc,_,sp,abi⟩ := done.returned
  have regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = t.regs.get? r := by
    intro r hr
    refine (h.frame.regs r hr).trans (abi r ?_).symm
    intro hit
    apply hr
    simp only [MayElicit.RVImage.scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [duringCall,volatileReg,ScratchRegister]
  have f : CallFrame a t t := by
    refine ⟨regs,?_,?_,RetainsRegs.refl t⟩
    · intro i hi
      rw [memory]
      exact (frame.ram i hi).trans (patchFrame.ram i hi)
    · intro i hi
      rw [memory]
      exact patchFrame.retains i (frame.retains i hi)
  refine ⟨⟨?_,f⟩,kept,output,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← e.located.entry];exact pc
  · change t.regs.get? .x2 = some (a.b.fp .linuxRV)
    change t.regs.get? .x2 = some (childSP .linuxRV a.b) at sp
    simpa [childSP,Quic.Put24.Contract.Profile.stack] using sp
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.arena
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.stream
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.request
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.packet
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.output
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.report
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.connection
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.space

end Quic.StreamFrame.RISCV64
