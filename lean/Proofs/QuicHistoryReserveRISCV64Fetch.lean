import Expected.QuicHistoryReserveContract
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.HistoryReserve.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail Quic.RISCV64.LinuxRAM

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive Site
  | alloc | free
  deriving DecidableEq, Repr

def call : Site → Linked.NestedCall
  | .alloc => (Linked.nested .linuxRV)[0]'(by decide)
  | .free => (Linked.nested .linuxRV)[1]'(by decide)

def halfword (offset : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (Linked.rvBytes[offset]!.toNat + 256 * Linked.rvBytes[offset+1]!.toNat)

def word (site : Site) : BitVec 32 :=
  halfword ((call site).offset + 2) ++ halfword (call site).offset

def immediate : Site → BitVec 21
  | .alloc => -58230
  | .free => -58116

def sitePC (site : Site) : Address :=
  Linked.entry .linuxRV + BitVec.ofNat 64 (call site).offset

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem linked_destination (site : Site) :
    sitePC site + (immediate site).signExtend 64 = (call site).destination := by
  cases site <;> decide +kernel

theorem linked_decode (site : Site) (s : RAMMachine)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (word site)).run s =
      .ok (.JAL (immediate site, .Regidx 1)) s := by
  have allocWord : word .alloc = 0xc8bf10ef#32 := by
    decide +kernel
  have freeWord : word .free = 0xcfdf10ef#32 := by
    decide +kernel
  cases site
  · rw [allocWord]
    unfold encdec_backwards immediate
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, noLanding, ↓reduceIte]
    rfl
  · rw [freeWord]
    unfold encdec_backwards immediate
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, noLanding, ↓reduceIte]
    rfl

theorem fetch_linked_call {mapping : LinuxMapping} {s : RAMMachine} (site : Site)
    (atPC : s.regs.get? .PC = some (sitePC site))
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : FetchGranules mapping s (sitePC site)
      (halfword (call site).offset) (halfword ((call site).offset + 2))) :
    (fetch ()).run s =
      .ok (.F_Base (halfword ((call site).offset + 2) ++ halfword (call site).offset)) s := by
  have aligned : Sail.BitVec.access (sitePC site) 0 = 0#1 := by cases site <;> decide +kernel
  have ordinary : isRVC (halfword (call site).offset) = false := by cases site <;> decide +kernel
  simpa only [ordinary, Bool.false_eq_true, if_false] using
    fetch_from_mapping _ _ _ atPC aligned compressed grant

end Quic.HistoryReserve.RISCV64
