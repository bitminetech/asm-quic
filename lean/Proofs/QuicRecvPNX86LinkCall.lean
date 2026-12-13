import Proofs.QuicRecvPNX86Working

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000

def callEntered (s : Cpu) (p : Address) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp - 8}
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr s.rip 5)
    rip := p}

theorem callEffect (s : Cpu) (disp : Word) (live : s.ms = none) (p : Address)
    (target : addr s.rip 5 + disp = p) (canon : canonical p = true) :
    step ⟨.call (.rel disp), 5⟩ s = callEntered s p := by
  have target' : s.rip + 5#64 + disp = p := target
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.push,
    Cpu.setReg, Cpu.writeMem, callEntered, target', canon, Regs.set, Regs.get, addr, Size.bytes]

theorem bodyStackBottom (g : Guest) : bodyStack g - 8 = frame g.machine := by
  simp [bodyStack, addr] <;> bv_omega

theorem callSetup {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (live : s.ms = none) (working : WorkingMem g s.mem)
    (saved : SavedWords g s.mem) (stack : s.regs.rsp = bodyStack g) {i : Fin receiverEncodings.length}
    {disp : Word} {target : Address} (inst : row i = ⟨.call (.rel disp), 5⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1)
    (tgt : addr s.rip 5 + disp = target) (canon : canonical target = true) :
    let t := callEntered s target
    Fragment l s [observe (row i) s] (callsAt l (row i) s t) t ∧
      WorkingMem g t.mem ∧ SavedWords g t.mem ∧ t.regs.rsp = frame g.machine ∧
      t.mem.readSize .q t.regs.rsp = addr s.rip 5 := by
  let t := callEntered s target
  have ran := one loaded i (workingRecv loaded working) live pc (show step (row i) s = t by
    rw [inst]; exact callEffect _ _ live _ tgt canon)
  have stackPush : s.regs.rsp - 8#64 = frame g.machine := by rw [stack]; exact bodyStackBottom g
  have saveWord : t.mem = s.mem.writeSize .q (addr (frame g.machine) 0) (addr s.rip 5) := by
    simp [t, callEntered, stackPush, zeroAddress]
  refine ⟨ran, ?_, ?_, stackPush, ?_⟩
  · rw [saveWord]
    exact keepWorking loaded working (Or.inl (frameWordAddress loaded 0 (by decide)))
  · rw [saveWord]
    exact savedAfterStore loaded saved (by decide) _
  · change t.mem.readSize .q (s.regs.rsp - 8#64) = _
    rw [saveWord, stackPush, zeroAddress]
    exact wordOn _ _ _

theorem insertBinding {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    Linked.insertEntry l = addr l.actualEntry 272 := by
  rw [l.entryIdentity, loaded.identity.1]
  cases os <;> simp [Linked.insertEntry, Linked.binding, OS.profile, addr] <;> bv_omega

theorem removeBinding {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    Linked.removeEntry l = addr l.actualEntry 384 := by
  rw [l.entryIdentity, loaded.identity.1]
  cases os <;> simp [Linked.removeEntry, Linked.binding, OS.profile, addr] <;> bv_omega

theorem boundLeafCanonical {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {r : Region} (member : r ∈ codeRegions l) {i : Nat} (off : i < r.size) :
    canonical (addr r.base i) = true :=
  loaded.canonicalMemory _ (by simp [member]) _ (leafPC loaded member off).1

theorem linkedInsertCall {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 226) (live : s.ms = none)
    (working : WorkingMem g s.mem) (saved : SavedWords g s.mem) (stack : s.regs.rsp = bodyStack g) :
    let t := callEntered s (Linked.insertEntry l)
    Fragment l s [observe (row ⟨62, by decide⟩) s] (callsAt l (row ⟨62, by decide⟩) s t) t ∧
      WorkingMem g t.mem ∧ SavedWords g t.mem ∧ t.regs.rsp = frame g.machine ∧
      t.mem.readSize .q t.regs.rsp = addr l.actualEntry 231 := by
  have target : addr s.rip 5 + (41 : Word) = Linked.insertEntry l := by
    rw [pc, insertBinding loaded, address_add]
    change addr (addr l.actualEntry 231) 41 = _
    rw [address_add]
  have canon := boundLeafCanonical loaded (r := insertRegion l) (by simp [x86CodeRegions])
    (i := 0) (by change 0 < Linked.insertX86.bytes.length; exact of_decide_eq_true rfl)
  change canonical (addr (Linked.insertEntry l) 0) = true at canon
  rw [zeroAddress] at canon
  have h := callSetup loaded live working saved stack (i := ⟨62, by decide⟩) rfl pc target canon
  rw [pc, address_add] at h
  exact h

theorem linkedRemoveCall {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 162) (live : s.ms = none)
    (working : WorkingMem g s.mem) (saved : SavedWords g s.mem) (stack : s.regs.rsp = bodyStack g) :
    let t := callEntered s (Linked.removeEntry l)
    Fragment l s [observe (row ⟨45, by decide⟩) s] (callsAt l (row ⟨45, by decide⟩) s t) t ∧
      WorkingMem g t.mem ∧ SavedWords g t.mem ∧ t.regs.rsp = frame g.machine ∧
      t.mem.readSize .q t.regs.rsp = addr l.actualEntry 167 := by
  have target : addr s.rip 5 + (217 : Word) = Linked.removeEntry l := by
    rw [pc, removeBinding loaded, address_add]
    change addr (addr l.actualEntry 167) 217 = _
    rw [address_add]
  have canon := boundLeafCanonical loaded (r := removeRegion l) (by simp [x86CodeRegions])
    (i := 0) (by change 0 < Linked.removeX86.bytes.length; exact of_decide_eq_true rfl)
  change canonical (addr (Linked.removeEntry l) 0) = true at canon
  rw [zeroAddress] at canon
  have h := callSetup loaded live working saved stack (i := ⟨45, by decide⟩) rfl pc target canon
  rw [pc, address_add] at h
  exact h

end Quic.RecvPN.X86_64
