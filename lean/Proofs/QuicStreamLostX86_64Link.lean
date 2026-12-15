import Proofs.QuicStreamLostX86_64Args
namespace Quic.StreamLoss.X86_64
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

theorem destination (c : Call os) :
    Offset c.d.b.entry 107 + 5#64 + 32 = c.d.b.target ∧ c.d.b.resume os.profile = Offset c.d.b.entry 112 := by
  constructor
  · rw [← c.d.loaded.target,c.d.childLoad.entryIdentity,c.d.loaded.callee,
      c.d.loaded.slide,← c.d.loaded.pc,c.d.load.entryIdentity,c.d.loaded.origin]
    cases os <;> simp only [RangesAdd.X86_64.OS.profile,Quic.StreamLost.Linked.entry,RangesAdd.Registered.linkedEntry,Offset] <;> bv_omega
  · cases os <;> simp only [RangesAdd.X86_64.OS.profile,Buffers.resume,Buffers.callPC,Quic.StreamLost.Linked.branch,Profile.callLength,Offset] <;> bv_omega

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

theorem rangeCall (h : At c c.d.marked 107 s) :
    let t := invoke c s c.d.b.target (c.d.b.resume os.profile)
    Route c s [cpu c.d.key 107 5 none (some ((frame c.d.b).base,8))] t ∧
    View c c.d.marked 6 t ∧ t.mem.readSize .q (frame c.d.b).base = c.d.b.resume os.profile := by
  have canon := c.canonicalAddress (c.d.b.callee os.profile) (by simp) c.d.b.target
    ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < calleeSize os.profile;cases os <;> decide)⟩
  exact callAt h 28 (by decide) rfl rfl (destination c).1 canon (destination c).2

end Quic.StreamLoss.X86_64
