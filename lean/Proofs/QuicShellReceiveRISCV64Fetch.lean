import Proofs.QuicShellReceivePath
import Proofs.QuicShellReceiveRISCV64Decode
import Expected.QuicShellReceiveRISCV64
import Proofs.QuicShellReceivePlan
import Proofs.RISCV64Resident
import Proofs.RISCV64WordRAM
import Proofs.QuicShellInitRISCV64Steps

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
open Quic.ShellSockaddr.RISCV64 (read)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u v : RAMMachine}

theorem wordWrite (s : RAMMachine) (a v : Word) : word (patchWord s a v) a = v := by
  have each (i : Nat) (h : i < 8) :
      read (patchWord s a v) (plus a i) = (v >>> (8 * i)).setWidth 8 := by
    unfold Quic.ShellSockaddr.RISCV64.read plus
    rw [patchWord_byte s a v i h]
    rfl
  have first : read (patchWord s a v) a = (v >>> (8*0)).setWidth 8 := by
    simpa [plus] using each 0 (by decide)
  unfold word
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),
    each 3 (by decide),each 2 (by decide),each 1 (by decide),first]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals
    simp (disch := omega) only [decide_eq_true,Bool.true_and,Nat.reduceMul,Nat.reduceAdd]
    congr 1
    omega

theorem wordCongr {a : Word} (same : ∀ i < 8,
    t.mem[(plus a i).toNat]? = s.mem[(plus a i).toNat]?) : word t a = word s a := by
  have each (i : Nat) (h : i < 8) : read t (plus a i) = read s (plus a i) := by
    unfold Quic.ShellSockaddr.RISCV64.read; rw [same i h]
  have first : read t a = read s a := by simpa [plus] using each 0 (by decide)
  unfold word
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),each 3 (by decide),each 2 (by decide),each 1 (by decide),first]
  rfl

theorem stableStart (c : Layout) (s : RAMMachine) : Stable c s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,.refl s⟩

theorem Stable.putReg (h : Stable c s t) (r : Register) (v : RegisterType r)
    (ok : r ∈ mutableRegs) : Stable c s (put t r v) := by
  refine ⟨?_,h.protectedBytes,h.resident⟩
  intro q away
  exact (read_put_other t r q v (fun eq => away (eq.symm ▸ ok))).trans (h.controls q away)

theorem Stable.write (h : Stable c s t) (a v : Word)
    (safe : ∀ i < 8, ¬ c.protectedRAM (plus a i).toNat) :
    Stable c s (patchWord t a v) := by
  have regs : (patchWord t a v).regs = t.regs := by
    clear h
    unfold patchWord
    generalize List.range 8 = bytes
    induction bytes generalizing t with
    | nil => rfl
    | cons i tail ih =>
      exact ih
  refine ⟨by rw [regs];exact h.controls,?_,h.resident.trans
    (RetainsRAM.patchList t a (List.range 8) (fun i => (v >>> (8 * i)).setWidth 8))⟩
  intro i protectedByte
  rw [patchWord_outside _ _ _ _ (fun j hj eq => safe j hj (eq ▸ protectedByte))]
  exact h.protectedBytes i protectedByte

theorem zca (e : Loaded c l p s) (h : Stable c s t) :
    (currentlyEnabled .Ext_Zca).run t = .ok true t :=
  zca_enabled t ((h.controls .misa (by decide)).trans e.misa)

theorem noLanding (e : Loaded c l p s) (h : Stable c s t) :
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t :=
  landing_pads_disabled t ((h.controls .cur_privilege (by decide)).trans e.privilege)
    (user_landing_disabled t ((h.controls .misa (by decide)).trans e.misa)
      ((h.controls .senvcfg (by decide)).trans e.supervisor)
      ((h.controls .menvcfg (by decide)).trans e.machine))

theorem fetchAt {off : Nat} (e : Loaded c l p s) (h : Stable c s t)
    (site : off ∈ offsets) (pc : t.regs.get? .PC = some (plus p.entry off)) :
    (fetch ()).run t =
      .ok (if isRVC (halfword off) then .F_RVC (halfword off)
        else .F_Base (highHalf c p off ++ halfword off)) t :=
  fetch_from_mapping _ _ _ pc (e.alignedCode off site) (zca e h)
    (initialFetchGranules_to_fetchGranules (e.program t h off site))

theorem advancePC (b : Address) (off n : Nat) :
    plus b off + BitVec.ofNat 64 n = plus b (off+n) := by
  rw [plus,plus,BitVec.ofNat_add,BitVec.add_assoc]

inductive DecodedAt (c : Layout) (p : Key) (s : RAMMachine) (off : Nat) :
    Nat → instruction → Prop
  | full (instr : instruction) (encoding : isRVC (halfword off) = false)
      (decode : (encdec_backwards (highHalf c p off ++ halfword off)).run s = .ok instr s) :
      DecodedAt c p s off 4 instr
  | compressed (instr : instruction) (encoding : isRVC (halfword off) = true)
      (decode : (encdec_compressed_backwards (halfword off)).run s = .ok instr s) :
      DecodedAt c p s off 2 instr

theorem retireAt {off width : Nat} {instr : instruction} {next : Address}
    (e : Loaded c l p s) (frame : Stable c s t)
    (pc : t.regs.get? .PC = some (plus p.entry off))
    (site : off ∈ offsets) (decoded : DecodedAt c p t off width instr)
    (effect : (executeSite instr).run (put t .nextPC (plus p.entry (off+width))) =
      .ok (.Retire_Success ()) u)
    (target : u.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run t = .ok true (put u .PC next) := by
  have fetched := fetchAt e frame site pc
  cases decoded with
  | full instr encoding decode =>
    simp only [encoding,Bool.false_eq_true,if_false] at fetched
    apply retire_base executeSite _ instr _ _ pc fetched decode _ target
    simpa only [advancePC] using effect
  | compressed instr encoding decode =>
    simp only [encoding,if_true] at fetched
    apply retire_compressed executeSite _ instr _ _ pc fetched decode _ target
    simpa only [advancePC] using effect

theorem localPC (e : Loaded c l p s) {off : Nat}
    (site : off ∈ offsets) (pc : t.regs.get? .PC = some (plus p.entry off)) :
    (engine c p env).pc t ≠ some p.ret := by
  have room : ∀ n ∈ offsets, n < bytes.length := by decide +kernel
  intro eq
  have back := Option.some.inj (pc.symm.trans eq)
  apply e.geometry.returns
  left
  rw [← back]
  exact offset_in e.geometry.code
    (show inside (p.body .receive .linuxRV) p.entry bytes.length from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (room off site)

theorem outsideChild (e : Loaded c l p s) {off : Nat} (site : off ∈ offsets) :
    (plus p.entry off == (image .receive .linuxRV).adapter + p.slide) = false := by
  have room : ∀ n ∈ offsets, n < bytes.length := by decide +kernel
  apply beq_eq_false_iff_ne.mpr
  intro eq
  apply e.geometry.adapter.1
  left
  rw [← eq]
  exact offset_in e.geometry.code
    (show inside (p.body .receive .linuxRV) p.entry bytes.length from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (room off site)

theorem cpuStep (e : Loaded c l p s) {off : Nat} {es : List Action} {ev : Event}
    (site : off ∈ offsets) (pc : t.regs.get? .PC = some (plus p.entry off))
    (away : off ∉ traps .receive)
    (obs : observe .receive p t = some ev)
    (step : (retireFetched executeSite).run t = .ok true u)
    (tail : Segment (engine c p env) p.ret u es v) :
    Segment (engine c p env) p.ret t (.cpu ev :: es) v := by
  have room : ∀ n ∈ offsets, n < 256 := by decide +kernel
  have n := room _ site
  have diff : (plus p.entry off - p.entry).toNat = off := by
    simp only [plus,BitVec.add_comm p.entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
    omega
  refine .next (localPC e site pc) ?_ tail
  change advance .receive p t = _
  simp only [advance,pc,outsideChild e site,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_some,diff,if_neg away,obs,step]
  rfl

theorem syscall (e : Loaded c l p s) (f : Stable c s t) {off : Nat}
    (pc : t.regs.get? .PC = some (plus p.entry off)) (atTrap : off ∈ traps .receive) :
    (engine c p env).step t = some (.native (some ⟨plus p.entry off,4,[]⟩) .kernel) := by
  have site : off ∈ offsets := by
    simp [traps] at atTrap
    subst off
    decide
  have fetched : (fetch ()).run t = .ok (.F_Base 0x73) t := by
    have h := fetchAt e f site pc
    simp [traps] at atTrap
    subst off
    rw [if_neg (by decide),highHalf,if_pos (by decide)] at h <;> exact h
  have diff : (plus p.entry off - p.entry).toNat = off := by
    simp only [plus,BitVec.add_comm p.entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
    simp [traps] at atTrap
    omega
  change advance .receive p t = _
  simp only [advance,pc,outsideChild e site,Bool.false_eq_true,if_false,Option.bind_some,Option.bind_eq_bind,diff,if_pos atTrap,
    service,fetched,decode_00000073 t (noLanding e f)]
  rfl

theorem multiplyFeatures (e : Loaded c l p s) (f : Stable c s t) :
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zmmul).run t = .ok true t := by
  have misa := (f.controls .misa (by decide)).trans e.misa
  constructor
  · simp only [currentlyEnabled, run_bind, run_pure, run_read t .misa _ misa]
    rw [show (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1) = true by decide +kernel]
  · simp only [currentlyEnabled, run_bind, run_pure, run_read t .misa _ misa]
    rw [show (hartSupports .Ext_Zmmul ||
      (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1)) = true by decide +kernel]

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
