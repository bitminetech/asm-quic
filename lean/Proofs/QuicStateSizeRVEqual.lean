import Proofs.QuicStateSizeRVTrace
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
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


open Quic.Baseline (Equal)
open Quic.StateSize.Registered hiding stackBase Ready
private theorem toLE_extract (v : Address) (j : Nat) (h : j < 8) :
    (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]


theorem value (e : Entry c n) (h : StateOK c n s 13 true) :
    registered.value n c (c,s) := by
  intro v hv
  change output (cfg c) = some v at hv
  have bound : v < 2^64 := by
    rcases outcomes (cfg c) with bad|⟨r,good,lt⟩
    · simp [output,bad] at hv
    · simp [output,good] at hv
      exact hv ▸ lt
  refine ⟨bound,?_⟩
  intro i hi
  change (s.mem[(c.physical (c.dest + BitVec.ofNat 64 i)).toNat]?).map UInt8.ofBitVec = _
  rw [e.resultMap i hi,h.count rfl v hv i hi,Option.map_some]
  have word := toLE_extract (BitVec.ofNat 64 v) i hi
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at word
  exact congrArg some word.symm

theorem memory (e : Entry c n) (h : StateOK c n s 13 true) :
    registered.frame n c (c,s) := by
  intro v away no
  exact congrArg (Option.map UInt8.ofBitVec) (h.frame (c.physical v)
    (fun hit => away (e.uniqueStack _ hit)) (fun _ ok hit => no ok (e.uniqueResult _ hit)))

def bridge : Bridge registered where
  checked := Quic.Layout.RISCV64.linux_equal
  invariant := fun l c s => s.context = subContext c s.machine ∧ AtLayout c l s.machine
  geometry := fun _ _ e => e.geometry
  safe := by intro ok; cases ok <;> decide +kernel
  bound := by intro ok; cases ok <;> decide +kernel
  start := by
    intro n c e
    obtain ⟨s,h,_⟩ := prepared e
    exact ⟨_,_,h⟩
  setup := by
    intro n c tr s e run
    obtain ⟨u,h,atCall⟩ := prepared e
    obtain ⟨trace,same⟩ := Segment.unique run.2 h.2
    have eq : s = embedded c u := by
      change s.machine = u at same
      have ctx := run.1
      rw [same] at ctx
      cases s
      unfold embedded; exact congr (congrArg Quic.Layout.RISCV64.State.mk ctx) same
    rw [eq]
    exact ⟨trace,admit e atCall,rfl,atCall⟩
  finish := by
    intro n c s t e inv _ out
    have eq : s = embedded c s.machine := by
      cases s; unfold embedded; exact congr (congrArg Quic.Layout.RISCV64.State.mk inv.1) rfl
    rw [eq] at out
    obtain ⟨u,run,h,ret,abi⟩ := finish e inv.2 out
    have done := left (t := t) e run abi
    refine ⟨⟨_,_,done⟩,?_⟩
    intro tr r leave
    obtain ⟨trace,final⟩ := Segment.unique leave.2 done.2
    have same : r = (c,u) := Prod.ext leave.1 final
    rw [same]
    exact ⟨trace,abi,ret.trans out.status,value e h,memory e h⟩

theorem linux_equal : LinuxExpected := bridge.equal

end Quic.StateSize.RISCV64
