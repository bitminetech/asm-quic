import Proofs.QuicShellCloseRISCV64Memory
import Proofs.QuicShellInitRISCV64Steps

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u v : RAMMachine}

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
    (engine p).pc t ≠ some p.ret := by
  have room : ∀ n ∈ offsets, n < bytes.length := by decide +kernel
  intro eq
  have back := Option.some.inj (pc.symm.trans eq)
  apply e.geometry.returns
  left
  rw [← back]
  exact offset_in e.geometry.code
    (show inside (p.body .linuxRV) p.entry bytes.length from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (room off site)

theorem cpuStep (e : Loaded c l p s) {off : Nat} {es : List Action} {ev : Event}
    (site : off ∈ offsets) (pc : t.regs.get? .PC = some (plus p.entry off))
    (away : off ≠ 50)
    (obs : observe p t = some ev)
    (step : (retireFetched executeSite).run t = .ok true u)
    (tail : Segment (engine p) p.ret u es v) :
    Segment (engine p) p.ret t (.cpu ev :: es) v := by
  have room : ∀ n ∈ offsets, n < 104 := by decide +kernel
  have n := room _ site
  have diff : plus p.entry off ≠ plus p.entry 50 := by
    intro he
    have h := congrArg (fun x => (x-p.entry).toNat) he
    simp only [plus,BitVec.add_comm p.entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at h
    omega
  refine .next (localPC e site pc) ?_ tail
  change advance p t = _
  simp only [advance,pc,Option.bind_eq_bind,Option.bind_some,if_neg diff,obs,step]
  rfl

theorem syscall (e : Loaded c l p s) (f : Stable c s t)
    (pc : t.regs.get? .PC = some (plus p.entry 50)) :
    (fetch ()).run t = .ok (.F_Base 0x73) t := by
  have h := fetchAt e f (off := 50) (by decide) pc
  rw [if_neg (by decide),highHalf,if_pos (by decide)] at h
  exact h

end Quic.ShellClose.RISCV64
