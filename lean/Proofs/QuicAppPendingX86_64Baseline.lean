import Expected.QuicAppPendingX86_64Baseline
import Proofs.QuicAppPendingX86_64Run
import Proofs.QuicAppPendingBaseline

namespace Quic.AppPending.X86_64

open X86
open Quic.Baseline
open Quic.AppPending.Baseline (address_contains byteFrame readOwnOutput portableOutput)
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.X86_64 (OS Entry Executes registered key)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private def widthAt (off : Nat) : Nat := widths[sites.idxOf off]!

private theorem sliceCertificate :
    (List.range image.length).all (fun i => widthAt i + i ≤ image.length &&
      decide (decode ((List.range (widthAt i)).map fun j => image[i+j]!) = decode (image.drop i))) = true := by
  decide +kernel

private theorem fetchExact {base : Val} {s : Cpu} {off : Nat} {inst : Instr}
    (loaded : Loaded base s.mem) (pc : s.rip = address base off) (fit : off < 2^64)
    (decoded : decode (image.drop off) = some inst) :
    off < image.length ∧ fetchInstruction base s = some inst := by
  have within : off < image.length := by
    by_cases h : off < image.length
    · exact h
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at decoded
      contradiction
  have all := (List.all_eq_true.mp sliceCertificate) off (List.mem_range.mpr within)
  obtain ⟨width, same⟩ := Bool.and_eq_true_iff.mp all
  have size : widthAt off + off ≤ image.length := of_decide_eq_true width
  have equal : decode ((List.range (widthAt off)).map fun j => image[off+j]!) =
      decode (image.drop off) := of_decide_eq_true same
  refine ⟨within, ?_⟩
  have sub : (s.rip - base).toNat = off := by
    rw [pc, address, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  unfold fetchInstruction
  rw [sub]
  change decode ((List.range (widthAt off)).map fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) = _
  have rows : (List.range (widthAt off)).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (List.range (widthAt off)).map (fun j => image[off+j]!) := by
    apply List.map_congr_left
    intro j hj
    have jb := List.mem_range.mp hj
    rw [pc, show address (address base off) j = address base (off + j) by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc], loaded _ (by omega)]
  rw [rows, equal, decoded]

private theorem liftSteps {base stop : Val} {s t : Cpu} {n : Nat}
    (steps : ExactSteps base n s t) (ret : t.rip = stop)
    (inside : ∀ off < image.length, address base off ≠ stop) :
    ∃ es, Executes base stop es s t ∧ es.length = n := by
  induction steps with
  | done => exact ⟨[], .done _ ret, rfl⟩
  | next live loaded pc fit decoded _ _ ih =>
    obtain ⟨es, tail, len⟩ := ih ret
    obtain ⟨within, fetched⟩ := fetchExact loaded pc fit decoded
    exact ⟨_, .next live (pc ▸ inside _ within) fetched tail, congrArg Nat.succ len⟩

private theorem correspondingChain (m : Mem) (table : Val) {head : Val} {slots : List Val}
    (chain : Quic.Expected.AppPending.Slots m.read table head slots) : SlotChain m table head slots := by
  induction chain with
  | «end» => exact .end
  | @next slot rest valid next ih =>
    apply SlotChain.next valid
    rw [read64_bytes]
    exact ih

private theorem imageSize (os : OS) : imageExtent os.profile = image.length := by
  cases os <;> decide +kernel

private theorem stackSize (os : OS) : os.profile.stack = 8 := by
  cases os <;> decide

theorem registered_execution {os : OS} {l : Load os.profile}
    {a : Arguments} {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    ∃ es t, Executes l.actualEntry (returnPC l) es s t ∧ es.length ≤ stepBound os.profile slots.length ∧
      t.rip = returnPC l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      OutcomeAgrees (registered os) a slots s t := by
  let p := key os l a slots s
  have table : tablePointer s = p.tableAddress := by
    unfold tablePointer readWord
    simp only [Regs.get, e.arguments.1, read64_bytes, BitVec.add_zero]
    rfl
  have head : headSlot s = p.head := by
    unfold headSlot readWord selected selectedMode connPointer
    simp only [Regs.get, read64_bytes, BitVec.add_zero, e.arguments.1, e.arguments.2.1]
    simp only [readWord, Regs.get, read64_bytes, BitVec.add_zero, e.arguments.2.1]
    rw [show a.offset + (0 : Val) = a.offset from BitVec.add_zero _]
    rfl
  have chain : SlotChain s.mem (tablePointer s) (headSlot s) slots := by
    rw [table, head]
    exact correspondingChain _ _ e.ownership.chain
  have inCode (i : Nat) (hi : i < image.length) :
      (codeRegion os.profile p).Contains (address l.actualEntry i) :=
    address_contains _ e.geometry.codeValid (by simpa [codeRegion, imageSize] using hi)
  have stopIn : (continuationRegion os.profile p).Contains (returnPC l) := by
    change (returnPC l).toNat ≤ (returnPC l).toNat ∧
      (returnPC l).toNat < (returnPC l).toNat + returnWidth os.profile
    cases os <;> simp [OS.profile, returnWidth]
  have inside (i : Nat) (hi : i < image.length) : address l.actualEntry i ≠ returnPC l := by
    intro equal
    have hit := inCode i hi
    rw [equal] at hit
    exact e.geometry.returnOutside _ hit stopIn
  have apart (r : Region) (member : r ∈ [p.args.stateRegion, p.args.offsetRegion, p.args.selectorRegion,
      codeRegion os.profile p, stackRegion os.profile p, continuationRegion os.profile p])
      {addr : Val} (loc : r.Contains addr) (j : Nat) (hj : j < 8) :
      addr ≠ s.regs.rcx + BitVec.ofNat 64 j := by
    rw [e.arguments.2.2.2]
    intro equal
    apply e.geometry.outputSeparate r member _ (address_contains _ e.geometry.outputValid hj)
    change r.Contains (a.output + BitVec.ofNat 64 j)
    rwa [← equal]
  have codeApart (i : Nat) (hi : i < image.length) (j : Nat) (hj : j < 8) :
      address l.actualEntry i ≠ s.regs.rcx + BitVec.ofNat 64 j :=
    apart _ (by simp) (inCode i hi) j hj
  have stackApart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j :=
    apart _ (by simp) (address_contains (stackRegion os.profile p) e.geometry.stackValid
      (by simpa [stackRegion, stackSize] using hi)) j hj
  have code : CanonicalCode l.actualEntry := by
    intro i hi
    apply e.codeCanonical
    cases os <;> exact hi
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := e.returnWord ▸ e.returnCanonical
  obtain ⟨n, t, steps, bound, live, reached, saved, outcome⟩ :=
    fetched_expected l.actualEntry s slots code e.image e.live (by simpa [address] using e.pc)
      chain codeApart stackApart ret
  rw [e.returnWord] at reached
  obtain ⟨es, exec, length⟩ := liftSteps steps reached inside
  refine ⟨es, t, exec, ?_, reached, live, ?_, ?_⟩
  · rw [length]
    cases os <;> exact bound
  · exact congrArg Regs.rsp saved
  · simpa only [OutcomeAgrees, registered, e.arguments.1, e.arguments.2.1,
      e.arguments.2.2.1, e.arguments.2.2.2] using outcome

end Quic.AppPending.X86_64
