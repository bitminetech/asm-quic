import Proofs.QuicRecvPNRISCV64Leaves

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def wrapperAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .ITYPE (-128, r 2, r 2, .ADDI))
  | 2 => some (2, .STORE (0, r 1, r 2, 8))
  | 4 => some (2, .STORE (8, r 8, r 2, 8))
  | 6 => some (2, .STORE (16, r 9, r 2, 8))
  | 8 => some (2, .STORE (24, r 18, r 2, 8))
  | 10 => some (2, .STORE (32, r 19, r 2, 8))
  | 12 => some (2, .STORE (40, r 20, r 2, 8))
  | 14 => some (2, .STORE (48, r 21, r 2, 8))
  | 16 => some (2, .STORE (56, r 22, r 2, 8))
  | 18 => some (2, .STORE (64, r 23, r 2, 8))
  | 20 => some (2, .STORE (72, r 24, r 2, 8))
  | 22 => some (2, .STORE (80, r 25, r 2, 8))
  | 24 => some (2, .STORE (88, r 26, r 2, 8))
  | 26 => some (2, .STORE (96, r 27, r 2, 8))
  | 28 => some (2, .RTYPE (r 10, r 0, r 19, .ADD))
  | 30 => some (4, .LOAD (0, r 11, r 20, false, 8))
  | 34 => some (2, .RTYPE (r 12, r 0, r 24, .ADD))
  | 36 => some (4, .ITYPE (80, r 19, r 21, .ADDI))
  | 40 => some (4, .LOAD (72, r 19, r 22, false, 8))
  | 44 => some (2, .ITYPE (12, r 0, r 5, .ADDI))
  | 46 => some (4, .BTYPE (136, r 22, r 5, .BLTU))
  | 50 => some (2, .ITYPE (0, r 0, r 23, .ADDI))
  | 52 => some (4, .BTYPE (98, r 22, r 23, .BGEU))
  | 56 => some (4, .SHIFTIOP (4, r 23, r 5, .SLLI))
  | 60 => some (2, .RTYPE (r 21, r 5, r 5, .ADD))
  | 62 => some (4, .LOAD (0, r 5, r 6, false, 8))
  | 66 => some (4, .LOAD (8, r 5, r 7, false, 8))
  | 70 => some (4, .BTYPE (62, r 20, r 7, .BLTU))
  | 74 => some (4, .BTYPE (98, r 6, r 20, .BGEU))
  | 78 => some (4, .ITYPE (-1, r 6, r 28, .ADDI))
  | 82 => some (4, .BTYPE (46, r 28, r 20, .BNE))
  | 86 => some (4, .STORE (0, r 20, r 5, 8))
  | 90 => some (4, .ITYPE (1, r 23, r 29, .ADDI))
  | 94 => some (4, .BTYPE (72, r 22, r 29, .BGEU))
  | 98 => some (4, .LOAD (16, r 5, r 30, false, 8))
  | 102 => some (4, .LOAD (24, r 5, r 31, false, 8))
  | 106 => some (2, .ITYPE (1, r 31, r 31, .ADDI))
  | 108 => some (4, .BTYPE (58, r 20, r 31, .BNE))
  | 112 => some (4, .STORE (0, r 30, r 5, 8))
  | 116 => some (2, .RTYPE (r 19, r 0, r 10, .ADD))
  | 118 => some (2, .STORE (112, r 29, r 2, 8))
  | 120 => some (2, .ITYPE (112, r 2, r 11, .ADDI))
  | 122 => some (4, .JAL (198, r 1))
  | 126 => some (2, .JAL (40, r 0))
  | 128 => some (2, .ITYPE (1, r 23, r 23, .ADDI))
  | 130 => some (2, .JAL (-78, r 0))
  | 132 => some (4, .ITYPE (1, r 7, r 28, .ADDI))
  | 136 => some (4, .BTYPE (10, r 28, r 20, .BNE))
  | 140 => some (4, .STORE (8, r 20, r 5, 8))
  | 144 => some (2, .JAL (22, r 0))
  | 146 => some (2, .RTYPE (r 23, r 0, r 29, .ADD))
  | 148 => some (2, .JAL (4, r 0))
  | 150 => some (2, .RTYPE (r 22, r 0, r 29, .ADD))
  | 152 => some (2, .STORE (112, r 29, r 2, 8))
  | 154 => some (2, .STORE (120, r 20, r 2, 8))
  | 156 => some (2, .RTYPE (r 19, r 0, r 10, .ADD))
  | 158 => some (2, .ITYPE (112, r 2, r 11, .ADDI))
  | 160 => some (2, .ITYPE (120, r 2, r 12, .ADDI))
  | 162 => some (4, .JAL (62, r 1))
  | 166 => some (4, .STORE (0, r 0, r 24, 8))
  | 170 => some (2, .JAL (8, r 0))
  | 172 => some (2, .ITYPE (1, r 0, r 5, .ADDI))
  | 174 => some (4, .STORE (0, r 5, r 24, 8))
  | 178 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 180 => some (2, .JAL (4, r 0))
  | 182 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 184 => some (2, .LOAD (0, r 2, r 1, false, 8))
  | 186 => some (2, .LOAD (8, r 2, r 8, false, 8))
  | 188 => some (2, .LOAD (16, r 2, r 9, false, 8))
  | 190 => some (2, .LOAD (24, r 2, r 18, false, 8))
  | 192 => some (2, .LOAD (32, r 2, r 19, false, 8))
  | 194 => some (2, .LOAD (40, r 2, r 20, false, 8))
  | 196 => some (2, .LOAD (48, r 2, r 21, false, 8))
  | 198 => some (2, .LOAD (56, r 2, r 22, false, 8))
  | 200 => some (2, .LOAD (64, r 2, r 23, false, 8))
  | 202 => some (2, .LOAD (72, r 2, r 24, false, 8))
  | 204 => some (2, .LOAD (80, r 2, r 25, false, 8))
  | 206 => some (2, .LOAD (88, r 2, r 26, false, 8))
  | 208 => some (2, .LOAD (96, r 2, r 27, false, 8))
  | 210 => some (2, .ITYPE (128, r 2, r 2, .ADDI))
  | 212 => some (2, .JALR (0, r 1, r 0))
  | _ => none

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

theorem wrapperDispatch (m : RAMMachine) (off : Nat) (inImage : off ∈ Linked.recvRV.starts)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeImageAt Linked.recvRV off).run m = .ok (wrapperAt off).get! m := by
  simp only [Linked.recvRV, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeImageAt
     first | rw [if_pos (by decide : isRVC (halfword _ _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _ _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

private theorem wrapperPresent (off : Nat) (inImage : off ∈ Linked.recvRV.starts) :
    some (wrapperAt off).get! = wrapperAt off := by
  simp only [Linked.recvRV, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fetchedWrapper {l : Quic.Put24.Contract.Load .linuxRV} {g : Guest} {m : RAMMachine}
    (loaded : Loaded l g) (frame : CallFrame g m) (off : Nat)
    (inImage : off ∈ Linked.recvRV.starts)
    (atPC : m.regs.get? .PC = some (Linked.addr l.actualEntry off))
    (aligned : Sail.BitVec.access (Linked.addr l.actualEntry off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    fetchDecode.run m = .ok (wrapperAt off) m := by
  rw [← wrapperPresent off inImage]
  exact fetchedImageDispatch (loaded.recvText m frame) off inImage atPC aligned compressed _
    (wrapperDispatch m off inImage compressed landingPads)

end Quic.RecvPN.RISCV64
