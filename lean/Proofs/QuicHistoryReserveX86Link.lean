import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Stack

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {data : Bytes}

theorem linkSpace (os : OS) : ScratchSlot os.profile 0 := by
  cases os <;> constructor <;> first | decide | (intro i h; change i < 6 at h; change 0+8 ≤ 120-8*i ∨ _;left;omega)

theorem pushAddress (c : Call os) :
    fp c.d.b - 8 = slot c.d.b os.profile 0 ∧ slot c.d.b os.profile 0 = (frame c.d.b).base := by
  unfold slot
  rw [stackFrame]
  simp only [fp,stack,Offset,frame];constructor <;> bv_omega

def invoke (c : Call os) (s : Cpu) (dest link : Val) :=
  {spill c s 0 link with regs := s.regs.set .rsp (frame c.d.b).base, rip := dest}

theorem callAt {j : Nat} {o dest link : Val} (h : At c data j s) (idx : Nat)
    (hi : idx < encodings.length) (offEq : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.call (.rel o),5⟩)
    (target : Offset c.d.b.entry j + 5#64 + o = dest)
    (valid : canonical dest = true) (ret : link = Offset c.d.b.entry (j+5)) :
    Route c s [cpu c.d.key j 5 none (some ((frame c.d.b).base,8))] (invoke c s dest link) ∧
    View c data 6 (invoke c s dest link) ∧
    (invoke c s dest link).mem.readSize .q (frame c.d.b).base = link := by
  obtain ⟨adj,eq⟩ := pushAddress c
  have fit := linkSpace os
  have view := (h.1.spilled fit link).view
  have safe := spillSafe c fit
  rw [eq] at safe
  refine ⟨tick hi (by rw [offEq];exact h.2) h.1.live h.1.code.caller dec ?_ ?_ ?_,view,?_⟩
  · simp [observe,h.2,h.1.sp,adj,eq]
    exact ⟨rfl,adj.trans eq⟩
  · exact ⟨(fun _ z => by cases z),(fun _ z => by cases z;exact Or.inr safe)⟩
  · have delta : s.rip + 5#64 + o = dest := by rw [h.2,target]
    have next : s.rip + 5#64 = link := by rw [h.2,ret];exact offPlus _ _ 5
    have sp : s.regs.rsp - 8#64 = (frame c.d.b).base := by rw [h.1.sp];exact adj.trans eq
    simp [step,Cpu.stopped,h.1.live,delta,valid,Cpu.push,Cpu.setReg,Cpu.setRip,invoke,spill,
      Value.writeView,Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,sp,eq]
    all_goals rw [next]
  · change (spill c s 0 link).mem.readSize .q (frame c.d.b).base = link
    rw [← eq,read8View _ _ (fit.top c.d),spillRead c s fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem freeCall (h : At c data 439 s) :
    Route c s [cpu c.d.key 439 5 none (some ((frame c.d.b).base,8))] (invoke c s c.d.b.release (HeapFree.Registered.returnPC c.d.freeLoad)) ∧
    View c data 6 (invoke c s c.d.b.release (HeapFree.Registered.returnPC c.d.freeLoad)) ∧ (invoke c s c.d.b.release (HeapFree.Registered.returnPC c.d.freeLoad)).mem.readSize .q (frame c.d.b).base =
      HeapFree.Registered.returnPC c.d.freeLoad := by
  refine callAt (o := -76332) h 112 (by decide) rfl rfl ?_ ?_ (freeLink c).2
  · rw [← (freeLink c).1];bv_omega
  · apply codeCanonical c (r := c.d.b.freeText os.profile) (by simp [Buffers.images])
    rw [freeSize];exact ⟨Nat.le_refl _,by dsimp;omega⟩

theorem allocCall (h : At c data 272 s) :
    Route c s [cpu c.d.key 272 5 none (some ((frame c.d.b).base,8))] (invoke c s c.d.b.allocator (HeapAlloc.Registered.returnPC c.d.allocLoad)) ∧
    View c data 6 (invoke c s c.d.b.allocator (HeapAlloc.Registered.returnPC c.d.allocLoad)) ∧ (invoke c s c.d.b.allocator (HeapAlloc.Registered.returnPC c.d.allocLoad)).mem.readSize .q (frame c.d.b).base =
      HeapAlloc.Registered.returnPC c.d.allocLoad := by
  refine callAt (o := -76405) h 69 (by decide) rfl rfl ?_ ?_ (allocLink c).2
  · rw [← (allocLink c).1];bv_omega
  · apply codeCanonical c (r := c.d.b.allocText os.profile) (by simp [Buffers.images])
    rw [allocSize];exact ⟨Nat.le_refl _,by dsimp;omega⟩


end Quic.HistoryReserve.X86_64
