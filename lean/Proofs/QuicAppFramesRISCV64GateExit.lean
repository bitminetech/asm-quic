import Proofs.QuicAppFramesLocal
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64GateStores

noncomputable section
namespace Quic.AppFrames.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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
variable {t : RAMMachine}

open Quic.StreamFree.Registered (wordAt)

structure AfterGate (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (ctx : GateContext) : Prop where
  active : Active l a t (callOffset (gateCall ctx.c) + 4) ctx.n
  bank : Installed .linuxRV a.b ctx.before (bytes a t) (controlSlots a)
  result : wordAt (bytes a t) (localPtr .linuxRV a.b 56) = decision ctx.gate ctx.c
  sequence : ctx.c = .retire → HasWord t 22 a.b.q.sequence.toBitVec

theorem gateExit (e : Loaded l a) (h : LiveGate a s ctx) (done : GatePost a s t ctx) :
    AfterGate l a t ctx := by
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (controlSlots a).map Prod.fst,
      bodyStart .linuxRV + 64 ≤ d ∨ d+8 ≤ bodyStart .linuxRV + 56 := by
    simp [controlSlots,dataSlots,saved,bodyStart]
  let u := MayElicit.RVImage.afterRing (gateArgs a s)
  let out := localPtr .linuxRV a.b 56
  have wr : canWrite a.b out 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),g.outWrite⟩
  have valid : out.toNat+8 ≤ 2^64 :=
    subvalid g.scratch (g.frameWord (off := 168) (by decide) (by decide))
  have memory : t.mem = (patch u (a.physical out) 8 (decision ctx.gate ctx.c)).mem := done.memory
  have stored : bytes a t = Quic.StreamFree.Registered.written (bytes a u) out (decision ctx.gate ctx.c) := by
    rw [bytes_mem_congr memory]
    exact store_bytes (s := u) e valid wr (decision ctx.gate ctx.c)
  obtain ⟨kept,output⟩ := bank.tail.lastWord g fresh stored
  have patchFrame := patch_frame e u out 8 (decision ctx.gate ctx.c) wr
  obtain ⟨pc,_,sp,abi⟩ := done.returned
  have regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = t.regs.get? r := by
    intro r hr
    refine (h.frame.regs r hr).trans (abi r ?_).symm
    intro hit
    apply hr
    simp only [MayElicit.RVImage.scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [duringCall,volatileReg,ScratchRegister]
  have f : CallFrame a t := by
    refine ⟨regs,?_,?_,?_⟩
    · intro i hi
      rw [memory]
      exact (frame.ram i hi).trans (patchFrame.ram i hi)
    · intro i hi
      rw [memory]
      exact patchFrame.retains i (frame.retains i hi)
    · intro q mem first
      have kept := h.frame.present q mem first
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [abi _ (by decide)] <;> exact kept
  refine ⟨⟨⟨?_,f⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,kept,output,?_⟩
  · rw [← e.located.entry]
    rw [h.gate_ra] at pc
    exact pc
  · change t.regs.get? .x2 = some (a.b.fp .linuxRV)
    change t.regs.get? .x2 = some (childSP .linuxRV a.b) at sp
    simpa [childSP,Quic.Put24.Contract.Profile.stack] using sp
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.arena
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.packet
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.connection
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.cursor
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.limit
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.report
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.space
  · unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.start
  · intro eq
    unfold HasWord
    rw [if_neg (by decide),abi _ (by decide)]
    exact h.sequence eq

end Quic.AppFrames.RISCV64
