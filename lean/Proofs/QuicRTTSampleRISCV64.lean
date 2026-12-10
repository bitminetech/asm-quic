import Requirements.QuicRTTSampleRISCV64

namespace Quic.RTTSample.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

set_option linter.unusedSimpArgs false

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

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x618c).run s = .ok (.C_LD (0, cr 3, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6705).run s = .ok (.C_LUI (1, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8d070713).run s = .ok (.ITYPE (2256, r 14, r 14, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x972a).run s = .ok (.C_ADD (r 14, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe30c).run s = .ok (.C_SD (0, cr 6, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02073283).run s = .ok (.LOAD (32, r 14, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x537d).run s = .ok (.C_LI (63, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode18 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00629d63).run s = .ok (.BTYPE (26, r 6, r 5, .BNE)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00629d63#32) 14 12)).run s =
      .ok .BNE s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode22 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0006b283).run s = .ok (.LOAD (0, r 13, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode26 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02573023).run s = .ok (.STORE (32, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode30 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe70c).run s = .ok (.C_SD (1, cr 6, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode32 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xeb0c).run s = .ok (.C_SD (2, cr 6, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode34 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0015d293).run s = .ok (.SHIFTIOP (1, r 11, r 5, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode38 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573c23).run s = .ok (.STORE (24, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode42 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xa061).run s = .ok (.C_J 68) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode44 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00873283).run s = .ok (.LOAD (8, r 14, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode48 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0055f363).run s = .ok (.BTYPE (6, r 5, r 11, .BGEU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x0055f363#32) 14 12)).run s =
      .ok .BGEU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode52 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x82ae).run s = .ok (.C_MV (r 5, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode54 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573423).run s = .ok (.STORE (8, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode58 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6210).run s = .ok (.C_LD (0, cr 4, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode60 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x04853303).run s = .ok (.LOAD (72, r 10, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode64 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00837313).run s = .ok (.ITYPE (8, r 6, r 6, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode68 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00030963).run s = .ok (.BTYPE (18, r 0, r 6, .BEQ)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00030963#32) 14 12)).run s =
      .ok .BEQ s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode72 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff50693).run s = .ok (.ITYPE (2047, r 10, r 13, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode76 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0316b303).run s = .ok (.LOAD (49, r 13, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode80 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00666363).run s = .ok (.BTYPE (6, r 6, r 12, .BLTU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00666363#32) 14 12)).run s =
      .ok .BLTU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode84 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x861a).run s = .ok (.C_MV (r 12, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode86 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40558333).run s = .ok (.RTYPE (r 5, r 11, r 6, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode90 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00c36363).run s = .ok (.BTYPE (6, r 12, r 6, .BLTU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00c36363#32) 14 12)).run s =
      .ok .BLTU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode94 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8d91).run s = .ok (.C_SUB (cr 3, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode96 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6b1c).run s = .ok (.C_LD (2, cr 6, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode98 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40b78833).run s = .ok (.RTYPE (r 11, r 15, r 16, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode102 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00b7f463).run s = .ok (.BTYPE (8, r 11, r 15, .BGEU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00b7f463#32) 14 12)).run s =
      .ok .BGEU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode106 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x41000833).run s = .ok (.RTYPE (r 16, r 0, r 16, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode110 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01873883).run s = .ok (.LOAD (24, r 14, r 17, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode114 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0028d293).run s = .ok (.SHIFTIOP (2, r 17, r 5, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode118 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x405882b3).run s = .ok (.RTYPE (r 5, r 17, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode122 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00285313).run s = .ok (.SHIFTIOP (2, r 16, r 6, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode126 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x929a).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode128 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0038f893).run s = .ok (.ITYPE (3, r 17, r 17, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode132 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00387813).run s = .ok (.ITYPE (3, r 16, r 16, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode136 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01183333).run s = .ok (.RTYPE (r 17, r 16, r 6, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode140 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x406282b3).run s = .ok (.RTYPE (r 6, r 5, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode144 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573c23).run s = .ok (.STORE (24, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode148 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0037d293).run s = .ok (.SHIFTIOP (3, r 15, r 5, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode152 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x405782b3).run s = .ok (.RTYPE (r 5, r 15, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode156 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0035d313).run s = .ok (.SHIFTIOP (3, r 11, r 6, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode160 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x929a).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode162 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8b9d).run s = .ok (.C_ANDI (7, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode164 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x899d).run s = .ok (.C_ANDI (7, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode166 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00f5b333).run s = .ok (.RTYPE (r 15, r 11, r 6, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode170 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x406282b3).run s = .ok (.RTYPE (r 6, r 5, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode174 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573823).run s = .ok (.STORE (16, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode178 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl



private theorem decode180 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

/-- Every instruction-start offset is paired with its pinned Sail decoder result. -/
def decodedSites : List (Nat × instruction) :=
  [(0, .C_LD (0, cr 3, cr 3)),
   (2, .C_LUI (1, r 14)),
   (4, .ITYPE (2256, r 14, r 14, .ADDI)),
   (8, .C_ADD (r 14, r 10)),
   (10, .C_SD (0, cr 6, cr 3)),
   (12, .LOAD (32, r 14, r 5, false, 8)),
   (16, .C_LI (63, r 6)),
   (18, .BTYPE (26, r 6, r 5, .BNE)),
   (22, .LOAD (0, r 13, r 5, false, 8)),
   (26, .STORE (32, r 5, r 14, 8)),
   (30, .C_SD (1, cr 6, cr 3)),
   (32, .C_SD (2, cr 6, cr 3)),
   (34, .SHIFTIOP (1, r 11, r 5, .SRLI)),
   (38, .STORE (24, r 5, r 14, 8)),
   (42, .C_J 68),
   (44, .LOAD (8, r 14, r 5, false, 8)),
   (48, .BTYPE (6, r 5, r 11, .BGEU)),
   (52, .C_MV (r 5, r 11)),
   (54, .STORE (8, r 5, r 14, 8)),
   (58, .C_LD (0, cr 4, cr 4)),
   (60, .LOAD (72, r 10, r 6, false, 8)),
   (64, .ITYPE (8, r 6, r 6, .ANDI)),
   (68, .BTYPE (18, r 0, r 6, .BEQ)),
   (72, .ITYPE (2047, r 10, r 13, .ADDI)),
   (76, .LOAD (49, r 13, r 6, false, 8)),
   (80, .BTYPE (6, r 6, r 12, .BLTU)),
   (84, .C_MV (r 12, r 6)),
   (86, .RTYPE (r 5, r 11, r 6, .SUB)),
   (90, .BTYPE (6, r 12, r 6, .BLTU)),
   (94, .C_SUB (cr 3, cr 4)),
   (96, .C_LD (2, cr 6, cr 7)),
   (98, .RTYPE (r 11, r 15, r 16, .SUB)),
   (102, .BTYPE (8, r 11, r 15, .BGEU)),
   (106, .RTYPE (r 16, r 0, r 16, .SUB)),
   (110, .LOAD (24, r 14, r 17, false, 8)),
   (114, .SHIFTIOP (2, r 17, r 5, .SRLI)),
   (118, .RTYPE (r 5, r 17, r 5, .SUB)),
   (122, .SHIFTIOP (2, r 16, r 6, .SRLI)),
   (126, .C_ADD (r 5, r 6)),
   (128, .ITYPE (3, r 17, r 17, .ANDI)),
   (132, .ITYPE (3, r 16, r 16, .ANDI)),
   (136, .RTYPE (r 17, r 16, r 6, .SLTU)),
   (140, .RTYPE (r 6, r 5, r 5, .SUB)),
   (144, .STORE (24, r 5, r 14, 8)),
   (148, .SHIFTIOP (3, r 15, r 5, .SRLI)),
   (152, .RTYPE (r 5, r 15, r 5, .SUB)),
   (156, .SHIFTIOP (3, r 11, r 6, .SRLI)),
   (160, .C_ADD (r 5, r 6)),
   (162, .C_ANDI (7, cr 7)),
   (164, .C_ANDI (7, cr 3)),
   (166, .RTYPE (r 15, r 11, r 6, .SLTU)),
   (170, .RTYPE (r 6, r 5, r 5, .SUB)),
   (174, .STORE (16, r 5, r 14, 8)),
   (178, .C_LI (0, r 10)),
   (180, .C_JR (r 1))]

theorem decodedSiteOffsets : decodedSites.map Prod.fst = offsets := rfl

theorem decodeImage (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLpad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (off : Nat) (i : instruction) (site : (off, i) ∈ decodedSites) :
    (if halfword off &&& 3 = 3 then
      encdec_backwards (halfword (off + 2) ++ halfword off)
    else encdec_compressed_backwards (halfword off)).run s = .ok i s := by
  simp only [decodedSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩
  · exact decode0 s compressed
  · exact decode2 s compressed
  · exact decode4 s noLpad
  · exact decode8 s compressed
  · exact decode10 s compressed
  · exact decode12 s noLpad
  · exact decode16 s compressed
  · exact decode18 s noLpad
  · exact decode22 s noLpad
  · exact decode26 s noLpad
  · exact decode30 s compressed
  · exact decode32 s compressed
  · exact decode34 s noLpad
  · exact decode38 s noLpad
  · exact decode42 s compressed
  · exact decode44 s noLpad
  · exact decode48 s noLpad
  · exact decode52 s compressed
  · exact decode54 s noLpad
  · exact decode58 s compressed
  · exact decode60 s noLpad
  · exact decode64 s noLpad
  · exact decode68 s noLpad
  · exact decode72 s noLpad
  · exact decode76 s noLpad
  · exact decode80 s noLpad
  · exact decode84 s compressed
  · exact decode86 s noLpad
  · exact decode90 s noLpad
  · exact decode94 s compressed
  · exact decode96 s compressed
  · exact decode98 s noLpad
  · exact decode102 s noLpad
  · exact decode106 s noLpad
  · exact decode110 s noLpad
  · exact decode114 s noLpad
  · exact decode118 s noLpad
  · exact decode122 s noLpad
  · exact decode126 s compressed
  · exact decode128 s noLpad
  · exact decode132 s noLpad
  · exact decode136 s noLpad
  · exact decode140 s noLpad
  · exact decode144 s noLpad
  · exact decode148 s noLpad
  · exact decode152 s noLpad
  · exact decode156 s noLpad
  · exact decode160 s compressed
  · exact decode162 s compressed
  · exact decode164 s compressed
  · exact decode166 s noLpad
  · exact decode170 s noLpad
  · exact decode174 s noLpad
  · exact decode178 s compressed
  · exact decode180 s compressed

#print axioms decodeImage

end Quic.RTTSample.RISCV64
