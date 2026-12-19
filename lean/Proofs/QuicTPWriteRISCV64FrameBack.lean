import Proofs.QuicTPWriteRISCV64Execute

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.TPInt.RISCV64.RegisteredTarget (Call model)
variable {c : Call} {log : CallLog}

theorem Certificate.platform (d : Certificate a k s key v c) (e : Loaded l a) (z : Environment a)
    (w : TPInt.Registered.Witness model c t log) : PlatformFrame a t := by
  obtain ⟨_,_,block,done,_⟩ := w.execution
  rw [d.base,d.finish] at block done
  have live : Staged a (stageDone (a.b.child .integer) 2 (c.plan.stage 2)) (assembled c.plan.stage) := by
    intro j hj
    have fetch := block j hj
    have fit := d.done.small
    have same : c.plan.physicalStack (112+j) = slot a (112+j) := by
      rw [c.stack _ (by omega),d.input,d.phys]; rfl
    rw [scratchAddr,Nat.zero_add,same] at fetch
    exact fetch
  have ready := d.done.restoreReady e z k live
  have f := (ready.loaded 13 (by decide)).1
  rw [done]
  exact (((((f.next _).change .x2 _ (by simp [platformReg])).pc _).next _).next _).pc _

def Preserves (s t : RAMMachine) :=
  ∀ i : Fin 13, t.regs.get? (restoreRegister i) = s.regs.get? (restoreRegister i)

theorem CallFrame.back (h : CallFrame a s) (f : PlatformFrame a t) (keep : Preserves s t) :
    CallFrame a t := by
  refine ⟨?_,f.ram,f.retains,h.present.transport ?_⟩
  · intro r hr
    by_cases outside : ¬platformReg r
    · exact f.regs r outside
    have ok := Classical.byContradiction outside
    have id : r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨
        r = .x25 ∨ r = .x26 ∨ r = .x27 := by
      simp only [platformReg,List.mem_cons,List.not_mem_nil,or_false] at ok
      simp only [duringCall,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases ok with tmp|rfl|rfl|rfl|rfl|rfl|rest
      · exact (hr (.inl tmp)).elim
      all_goals first | exact rest | simp at hr
    apply (h.regs r hr).trans
    rcases id with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (keep 4).symm
    · exact (keep 5).symm
    · exact (keep 6).symm
    · exact (keep 7).symm
    · exact (keep 8).symm
    · exact (keep 9).symm
    · exact (keep 10).symm
    · exact (keep 11).symm
    · exact (keep 12).symm
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact (keep 1).symm
    · exact (keep 2).symm
    · exact (keep 3).symm

theorem CallFrame.saved (h : CallFrame a s) (e : Loaded l a) (k : Fin 6)
    (link : s.regs.get? .x1 = some (continuation (a.calls k))) :
    ∀ i : Fin 13, (s.regs.get? (restoreRegister i)).isSome := by
  intro i
  have known : ∀ i : Fin 13, restoreRegister i = .x1 ∨
      restoreRegister i ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] := by
    decide +kernel
  rcases known i with hit|hit
  · rw [hit,link]; rfl
  have start := e.registers (restoreRegister i) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit ⊢
    rcases hit with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx <;> simp [hx])
  by_cases first : restoreRegister i ∈ [.x8,.x9,.x18]
  · exact h.present _ first start
  have other : ¬duringCall (restoreRegister i) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx <;>
      simp [hx,duringCall,volatileReg,ScratchRegister] at first ⊢
  rw [← h.regs _ other]
  exact start

end Quic.TPWrite.RISCV64
