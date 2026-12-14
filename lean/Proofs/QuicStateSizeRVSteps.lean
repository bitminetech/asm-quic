import Expected.QuicStateSizeRV
import Proofs.QuicStateSizeContract
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

abbrev r : BitVec 5 → regidx := .Regidx

def atSite (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset


theorem Stable.putReg {c : Context} {s : RAMMachine} (h : Stable c s)
    (reg : Register) (v : RegisterType reg) (ok : reg ∈ mutableRegs) :
    Stable c (put s reg v) := by
  refine ⟨?_,h.2⟩
  intro q outside
  exact (read_put_other s reg q v (fun eq => outside (eq.symm ▸ ok))).trans (h.1 q outside)

theorem Stable.restore {c : Context} {s : RAMMachine} (h : Stable c s)
    (reg : Register) {v : RegisterType reg} (eq : c.entry.regs.get? reg = some v) :
    Stable c (put s reg v) := by
  refine ⟨?_,h.2⟩
  intro q outside
  by_cases same : q = reg
  · subst q; exact (read_put _ _ _).trans eq.symm
  · exact (read_put_other _ _ _ _ same).trans (h.1 q outside)

theorem zca {c : Context} {n : Load .linuxRV} {s : RAMMachine} (e : Entry c n) (h : Stable c s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  zca_enabled s ((h.1 .misa (by decide)).trans e.misa)

theorem noLanding {c : Context} {n : Load .linuxRV} {s : RAMMachine} (e : Entry c n) (h : Stable c s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_pads_disabled s ((h.1 .cur_privilege (by decide)).trans e.privilege)
    (user_landing_disabled s ((h.1 .misa (by decide)).trans e.misa)
      ((h.1 .senvcfg (by decide)).trans e.supervisor) ((h.1 .menvcfg (by decide)).trans e.machine))

theorem fetchAt {c : Context} {n : Load .linuxRV} {t : RAMMachine} {off : Nat}
    (e : Entry c n) (f : Stable c t)
    (site : off ∈ offsets) (pc : t.regs.get? .PC = some (atSite c.base off)) :
    (fetch ()).run t =
      .ok (if isRVC (halfword off) then .F_RVC (halfword off)
        else .F_Base (highHalf c.mapping c.base off ++ halfword off)) t := by
  exact fetch_from_mapping _ _ _ pc (e.alignedCode off site) (zca e f)
    (initialFetchGranules_to_fetchGranules (e.image t f off site))

theorem Fetched.append {base : Address} {s t u : RAMMachine} {a b : List TraceEvent}
    (left : Fetched base s a t) (right : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction left with
  | done => exact right
  | next observation retire _ tail => exact .next observation retire (tail right)

theorem atSite_advance (base : Address) (off w : Nat) :
    atSite base off + BitVec.ofNat 64 w = atSite base (off+w) := by
  rw [atSite, atSite, BitVec.ofNat_add, BitVec.add_assoc]

theorem offsetAt (base : Address) (off : Nat) (fit : off < 2^64) :
    (atSite base off - base).toNat = off := by
  unfold atSite
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

theorem alignedOffset (p : Address) (i : Nat)
    (aligned : p.toNat % 8 = 0) (multiple : i % 8 = 0) :
    (p + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  simp [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple]

inductive DecodedAt (c : Context) (s : RAMMachine) (off : Nat) : Nat → instruction → Prop
  | full (instr : instruction) (encoding : isRVC (halfword off) = false)
      (decode : (encdec_backwards (BitVec.append (highHalf c.mapping c.base off) (halfword off))).run s =
        .ok instr s) : DecodedAt c s off 4 instr
  | compressed (instr : instruction) (encoding : isRVC (halfword off) = true)
      (decode : (encdec_compressed_backwards (halfword off)).run s = .ok instr s) :
      DecodedAt c s off 2 instr

theorem wordAt (m : LinuxMapping) (base : Address) (off : Nat) (valid : off + 4 ≤ bytes.length) :
    BitVec.append (highHalf m base off) (halfword off) = BitVec.append (halfword (off + 2)) (halfword off) := by
  rw [highHalf, if_pos valid]

theorem retireAt {c : Context} {n : Load .linuxRV} {s t : RAMMachine}
    {off width : Nat} {instr : instruction} {next : Address}
    (e : Entry c n) (frame : Stable c s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (site : off ∈ offsets) (decoded : DecodedAt c s off width instr)
    (effect : (executeSite instr).run (put s .nextPC (atSite c.base (off + width))) =
      .ok (.Retire_Success ()) t)
    (target : t.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put t .PC next) := by
  have fetch := fetchAt e frame site pc
  cases decoded with
  | full instr encoding decode =>
    simp only [encoding, Bool.false_eq_true, if_false] at fetch
    apply retire_base executeSite _ instr _ _ pc fetch decode _ target
    simpa only [atSite_advance] using effect
  | compressed instr encoding decode =>
    simp only [encoding, if_true] at fetch
    apply retire_compressed executeSite _ instr _ _ pc fetch decode _ target
    simpa only [atSite_advance] using effect

def stage (c : Context) (s : RAMMachine) (off width : Nat) : RAMMachine :=
  put s .nextPC (atSite c.base (off + width))

theorem wordRegs (s : RAMMachine) (addr v : Address) :
    (patchWord s addr v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i tail step => exact step _

private theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + offset = address) (word : Address) :
    (vmem_write baseReg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg baseReg 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned baseReg pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

theorem add_immediate {s t : RAMMachine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl


private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

theorem executeLoad (s t : RAMMachine) (rs rd : regidx) (imm : BitVec 12) (data : Address)
    (read : (vmem_read rs (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) (write : (wX_bits rd data).run s = .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits rd (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]


theorem grantRead {c : Context} {n : Load .linuxRV} {s : RAMMachine} {p off value : Address}
    (e : Entry c n) (f : Stable c s) (reg : regidx)
    (src : (rX_bits reg).run s = .ok p s)
    (g : ReadGrant s (p + off) value) (align : (p + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s := by
  obtain ⟨mapping, access, eq⟩ := g.access
  obtain ⟨bits,status,mp⟩ := g.mstatus
  obtain ⟨mode,trans⟩ := g.mode
  rw [← eq]
  exact registerWordRead reg src g.unmasked bits mode status mp
    ((f.1 .cur_privilege (by decide)).trans e.privilege) trans access align

theorem Stable.patch {c : Context} {s : RAMMachine} (f : Stable c s) (a x : Address)
    (safe : ∀ p, Within a 8 p → ¬ c.footprint p.toNat) : Stable c (patchWord s a x) := by
  refine ⟨?_,?_⟩
  · rw [wordRegs]; exact f.1
  · intro i covered
    rw [patchWord_outside _ _ _ _ (fun j hj eq => safe _ ⟨j,hj,rfl⟩ (eq ▸ covered))]
    exact f.2 i covered

theorem read1 (s : RAMMachine) (value : Address) (known : s.regs.get? .x1 = some value) :
    (rX_bits (r 1)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 value known]

theorem write1 (s : RAMMachine) (value : Address) :
    (wX_bits (r 1) value).run s = .ok () (put s .x1 value) := rfl

theorem read2 (s : RAMMachine) (value : Address) (known : s.regs.get? .x2 = some value) :
    (rX_bits (r 2)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 value known]

theorem write2 (s : RAMMachine) (value : Address) :
    (wX_bits (r 2) value).run s = .ok () (put s .x2 value) := rfl

theorem read5 (s : RAMMachine) (value : Address) (known : s.regs.get? .x5 = some value) :
    (rX_bits (r 5)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 value known]

theorem write5 (s : RAMMachine) (value : Address) :
    (wX_bits (r 5) value).run s = .ok () (put s .x5 value) := rfl

theorem read6 (s : RAMMachine) (value : Address) (known : s.regs.get? .x6 = some value) :
    (rX_bits (r 6)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 value known]

theorem write6 (s : RAMMachine) (value : Address) :
    (wX_bits (r 6) value).run s = .ok () (put s .x6 value) := rfl

theorem read8 (s : RAMMachine) (value : Address) (known : s.regs.get? .x8 = some value) :
    (rX_bits (r 8)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x8 value known]

theorem write8 (s : RAMMachine) (value : Address) :
    (wX_bits (r 8) value).run s = .ok () (put s .x8 value) := rfl

theorem read9 (s : RAMMachine) (value : Address) (known : s.regs.get? .x9 = some value) :
    (rX_bits (r 9)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x9 value known]

theorem write9 (s : RAMMachine) (value : Address) :
    (wX_bits (r 9) value).run s = .ok () (put s .x9 value) := rfl

theorem read10 (s : RAMMachine) (value : Address) (known : s.regs.get? .x10 = some value) :
    (rX_bits (r 10)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 value known]

theorem write10 (s : RAMMachine) (value : Address) :
    (wX_bits (r 10) value).run s = .ok () (put s .x10 value) := rfl

theorem read11 (s : RAMMachine) (value : Address) (known : s.regs.get? .x11 = some value) :
    (rX_bits (r 11)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 value known]

theorem write11 (s : RAMMachine) (value : Address) :
    (wX_bits (r 11) value).run s = .ok () (put s .x11 value) := rfl

theorem read18 (s : RAMMachine) (value : Address) (known : s.regs.get? .x18 = some value) :
    (rX_bits (r 18)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x18 value known]

theorem write18 (s : RAMMachine) (value : Address) :
    (wX_bits (r 18) value).run s = .ok () (put s .x18 value) := rfl

theorem read19 (s : RAMMachine) (value : Address) (known : s.regs.get? .x19 = some value) :
    (rX_bits (r 19)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x19 value known]

theorem write19 (s : RAMMachine) (value : Address) :
    (wX_bits (r 19) value).run s = .ok () (put s .x19 value) := rfl

theorem read20 (s : RAMMachine) (value : Address) (known : s.regs.get? .x20 = some value) :
    (rX_bits (r 20)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x20 value known]

theorem write20 (s : RAMMachine) (value : Address) :
    (wX_bits (r 20) value).run s = .ok () (put s .x20 value) := rfl

theorem read21 (s : RAMMachine) (value : Address) (known : s.regs.get? .x21 = some value) :
    (rX_bits (r 21)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x21 value known]

theorem write21 (s : RAMMachine) (value : Address) :
    (wX_bits (r 21) value).run s = .ok () (put s .x21 value) := rfl

theorem read22 (s : RAMMachine) (value : Address) (known : s.regs.get? .x22 = some value) :
    (rX_bits (r 22)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x22 value known]

theorem write22 (s : RAMMachine) (value : Address) :
    (wX_bits (r 22) value).run s = .ok () (put s .x22 value) := rfl

theorem read23 (s : RAMMachine) (value : Address) (known : s.regs.get? .x23 = some value) :
    (rX_bits (r 23)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x23 value known]

theorem write23 (s : RAMMachine) (value : Address) :
    (wX_bits (r 23) value).run s = .ok () (put s .x23 value) := rfl

theorem read24 (s : RAMMachine) (value : Address) (known : s.regs.get? .x24 = some value) :
    (rX_bits (r 24)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x24 value known]

theorem write24 (s : RAMMachine) (value : Address) :
    (wX_bits (r 24) value).run s = .ok () (put s .x24 value) := rfl

theorem read25 (s : RAMMachine) (value : Address) (known : s.regs.get? .x25 = some value) :
    (rX_bits (r 25)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x25 value known]

theorem write25 (s : RAMMachine) (value : Address) :
    (wX_bits (r 25) value).run s = .ok () (put s .x25 value) := rfl

theorem read26 (s : RAMMachine) (value : Address) (known : s.regs.get? .x26 = some value) :
    (rX_bits (r 26)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x26 value known]

theorem write26 (s : RAMMachine) (value : Address) :
    (wX_bits (r 26) value).run s = .ok () (put s .x26 value) := rfl

theorem read27 (s : RAMMachine) (value : Address) (known : s.regs.get? .x27 = some value) :
    (rX_bits (r 27)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x27 value known]

theorem write27 (s : RAMMachine) (value : Address) :
    (wX_bits (r 27) value).run s = .ok () (put s .x27 value) := rfl


theorem read12 (s : RAMMachine) (value : Address) (known : s.regs.get? .x12 = some value) :
    (rX_bits (r 12)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 value known]

theorem write12 (s : RAMMachine) (value : Address) :
    (wX_bits (r 12) value).run s = .ok () (put s .x12 value) := rfl

end Quic.StateSize.RISCV64
