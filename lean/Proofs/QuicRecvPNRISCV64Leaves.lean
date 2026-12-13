import Expected.QuicRangeInsertRISCV64Decode
import Expected.QuicRangeRemoveRISCV64Decode
import Models.QuicRecvPNRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev InsertCode := Quic.RangeInsert.RISCV64.imageBytes
private abbrev RemoveCode := Quic.RangeRemove.RISCV64.imageBytes

theorem insertBytes : Linked.insertRV.bytes.map UInt8.toBitVec = InsertCode ++ [0x13, 0x00] := by decide +kernel
theorem removeBytes : Linked.removeRV.bytes.map UInt8.toBitVec = RemoveCode ++ [0x13, 0x06] := by decide +kernel

theorem insertSites : Linked.insertRV.starts = Quic.RangeInsert.RISCV64.sites := by decide +kernel
theorem removeSites : Linked.removeRV.starts = Quic.RangeRemove.RISCV64.sites := by decide +kernel

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RAMMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl
private theorem run_pure {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl
private theorem run_decode_register (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]


set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

def decodeImageAt (code : Linked.Code) (off : Nat) : SailM (Nat × instruction) := do
  let low := halfword code off
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, ← encdec_backwards (halfword code (off + 2) ++ low))

theorem insertDispatch (m : RAMMachine) (off : Nat)
    (inImage : off ∈ Linked.insertRV.starts)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeImageAt Linked.insertRV off).run m = .ok (Quic.RangeInsert.RISCV64.expandedAt off).get! m := by
  rw [insertSites] at inImage
  simp only [Quic.RangeInsert.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeImageAt
     first | rw [if_pos (by decide : isRVC (halfword _ _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _ _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

theorem removeDispatch (m : RAMMachine) (off : Nat)
    (inImage : off ∈ Linked.removeRV.starts)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeImageAt Linked.removeRV off).run m = .ok (Quic.RangeRemove.RISCV64.expandedAt off).get! m := by
  rw [removeSites] at inImage
  simp only [Quic.RangeRemove.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeImageAt
     first | rw [if_pos (by decide : isRVC (halfword _ _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _ _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

theorem fetchedImageDispatch {g : Guest} {m : RAMMachine} {base : Address}
    {code : Linked.Code} (text : TextGrant g m base code) (off : Nat)
    (inImage : off ∈ code.starts) (atPC : m.regs.get? .PC = some (Linked.addr base off))
    (aligned : Sail.BitVec.access (Linked.addr base off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (inst : Nat × instruction) (decoded : (decodeImageAt code off).run m = .ok inst m) :
    fetchDecode.run m = .ok (some inst) m := by
  have image := text off inImage
  have fetched := fetch_from_mapping (Linked.addr base off) (halfword code off)
    (halfword code (off + 2)) atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  unfold fetchDecode
  rw [run_bind, fetched]
  have lifted : ((some <$> decodeImageAt code off).run m) = .ok (some inst) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decodeImageAt
  by_cases hc : isRVC (halfword code off) = true
  · simp only [hc, if_pos, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword code off)).run m <;> rfl
  · simp only [hc, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword code (off + 2) ++ halfword code off)).run m <;> rfl

private theorem insertInstructionPresent (off : Nat) (inImage : off ∈ Linked.insertRV.starts) :
    some (Quic.RangeInsert.RISCV64.expandedAt off).get! = Quic.RangeInsert.RISCV64.expandedAt off := by
  rw [insertSites] at inImage
  simp only [Quic.RangeInsert.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fetchedInsert {l : Quic.Put24.Contract.Load .linuxRV} {g : Guest} {m : RAMMachine}
    (loaded : Loaded l g) (frame : CallFrame g m) (off : Nat)
    (inImage : off ∈ Linked.insertRV.starts)
    (atPC : m.regs.get? .PC = some (Linked.addr (Linked.insertEntry l) off))
    (aligned : Sail.BitVec.access (Linked.addr (Linked.insertEntry l) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    fetchDecode.run m = .ok (Quic.RangeInsert.RISCV64.expandedAt off) m := by
  rw [← insertInstructionPresent off inImage]
  exact fetchedImageDispatch (loaded.insertText m frame) off inImage atPC aligned compressed _
    (insertDispatch m off inImage compressed landingPads)

private theorem removeInstructionPresent (off : Nat) (inImage : off ∈ Linked.removeRV.starts) :
    some (Quic.RangeRemove.RISCV64.expandedAt off).get! = Quic.RangeRemove.RISCV64.expandedAt off := by
  rw [removeSites] at inImage
  simp only [Quic.RangeRemove.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fetchedRemove {l : Quic.Put24.Contract.Load .linuxRV} {g : Guest} {m : RAMMachine}
    (loaded : Loaded l g) (frame : CallFrame g m) (off : Nat)
    (inImage : off ∈ Linked.removeRV.starts)
    (atPC : m.regs.get? .PC = some (Linked.addr (Linked.removeEntry l) off))
    (aligned : Sail.BitVec.access (Linked.addr (Linked.removeEntry l) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    fetchDecode.run m = .ok (Quic.RangeRemove.RISCV64.expandedAt off) m := by
  rw [← removeInstructionPresent off inImage]
  exact fetchedImageDispatch (loaded.removeText m frame) off inImage atPC aligned compressed _
    (removeDispatch m off inImage compressed landingPads)

end Quic.RecvPN.RISCV64
