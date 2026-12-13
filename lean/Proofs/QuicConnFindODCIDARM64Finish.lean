import Proofs.QuicConnFindODCIDARM64Capacity
import Proofs.QuicRd8ARM64

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (stableCell stableAll)

set_option maxHeartbeats 2000000

theorem stableImage {base p : Word} {m : Memory} (value : Word) (loaded : HasImage base m)
    (apart : ∀ i j, i < 252 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 63 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]


def stored (s : State) : State :=
  (s.setMem (s.mem.write64 (s.readReg64 (g 5)) (s.readReg64 (g 12)))).advancePC

theorem storeOutput {base target : Word} {s : State} (h : Ready base target 60 s)
    (writable : s.mem.canWrite (s.readReg64 (g 5)) 8 = true)
    (apart : ∀ i j, i < 252 → j < 8 →
      base + BitVec.ofNat 64 i ≠ s.readReg64 (g 5) + BitVec.ofNat 64 j) :
    Prefix (program base) target s (eventsAt base [60] [⟨.write,s.readReg64 (g 5),8⟩])
      (stored s) ∧ Ready base target 61 (stored s) := by
  have a := via ⟨60,by decide⟩ h (t := stored s) (by
    change (program base).evalInst (.str .X64 (g 12) (.Offset (g 5) 0)) s = stored s
    rw [store64 (program base) s 12 5 0 (by simpa using writable)]
    have zero : s.readReg64 (g 5) + (0 : Word) = s.readReg64 (g 5) := BitVec.add_zero _
    exact congrArg (fun p => (s.setMem (s.mem.write64 p (s.readReg64 (g 12)))).advancePC) zero)
  constructor
  · simpa [instructionTrace, eventsAt, observe, atSite, instructions, h.pc] using a
  · refine ⟨?_,stableImage _ h.code apart,h.running,h.distinct⟩
    change s.pc + 4 = ip base 61
    rw [h.pc]
    simp [ip, BitVec.add_assoc]

theorem execSuccessReturn {base target : Word} {s : State} (h : Ready base target 60 s)
    (writable : s.mem.canWrite (s.readReg64 (g 5)) 8 = true)
    (apart : ∀ i j, i < 252 → j < 8 →
      base + BitVec.ofNat 64 i ≠ s.readReg64 (g 5) + BitVec.ofNat 64 j)
    (link : s.readReg64 (g 30) = target) :
    Fetched (program base) target s (eventsAt base [60,61,62] [⟨.write,s.readReg64 (g 5),8⟩])
      ((rwrite (stored s) 0 0).setPC target) := by
  obtain ⟨a,ha⟩ := storeOutput h writable apart
  obtain ⟨b,hb⟩ := stepMove ⟨61,by decide⟩ 0 0 ha rfl
  have l : (rwrite (stored s) 0 0).readReg64 (g 30) = target := by
    simpa [stored,rwrite,State.readReg64,State.readReg,State.advancePC,State.setPC,State.setMem,
      State.writeReg64,State.writeReg,RegFile.read,RegFile.write,g] using link
  have c := stepRet ⟨62,by decide⟩ hb rfl l
  simpa [eventsAt_append] using (a.append (b.append c)).finish (by rfl)

end Quic.ConnFindODCID.ARM64
