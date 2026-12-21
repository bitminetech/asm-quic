import Proofs.QuicOnAckRISCV64RecordRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (written)
variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {q : Request} {t : RAMMachine}

theorem recordBack (act : Active l a q s (callOffset k.call)) (e : Loaded l a)
    (fresh : ∀ d ∈ slots.map Prod.fst, 168+8 ≤ d ∨ d+8 ≤ 168) :
    let u := callStep l.actualEntry (callOffset k.call) (a.b.child k.call.kind) s
    AtRecord a m slots k i u → RecordEvidence a k (recordInput a.b m i).word u t → Active l a q t (callOffset k.call + 4) ∧
      Installed .linuxRV a.b m (bytes a t) ((168,(recordInput a.b m i).word) :: slots) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧ (∀ v, HasWord s 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord s 24 v → HasWord t 24 v) := by
  intro u h done
  have g := e.geometry
  have addr : recordOut .linuxRV a.b = cell .linuxRV a.b 168 := by
    rfl
  have wr := show writes .linuxRV a.b (recordOut .linuxRV a.b) 8 from .inr g.recordOutHit
  have ok : canWrite a.b (recordOut .linuxRV a.b) 8 :=
    h.writable e
  have memory : t.mem = (patch u (a.physical (recordOut .linuxRV a.b)) 8
      ((recordInput a.b m i).word)).mem := done.mem
  have resident := patch_frame e u _ _ ((recordInput a.b m i).word) ok
  have returned : ResidentFrame a.footprint u t := by
    refine ⟨?_,?_,?_⟩
    · intro q away
      symm
      apply done.keeps <;> intro eq <;> subst q <;> apply away <;> simp [ScratchRegister]
    · intro i hi
      rw [memory];exact resident.2 i hi
    · intro i hi
      rw [memory];exact resident.retains i hi
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans (returned.1 r fun h => hr (.inl (.inl h))),
      fun i hi => (h.frame.ram i hi).trans (returned.2 i hi),
      fun i hi => returned.retains i (h.frame.retains i hi),?_⟩
    intro r saved hr
    have base := h.frame.present r saved hr
    have valid : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [done.keeps _ valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2.1 valid.2.2.2.2.2.2]
    exact base
  have mem : bytes a t = written (bytes a u) (recordOut .linuxRV a.b)
      ((recordInput a.b m i).word) := by
    rw [bytes_mem_congr memory]
    exact store_bytes e (subvalid g.scratch g.recordOutHit) ok _
  have pc : t.regs.get? .PC = some (address l.actualEntry (callOffset k.call + 4)) := by
    rw [address,← e.located.entry]
    exact done.pc
  have keep (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : xreg i ≠ .PC ∧ xreg i ≠ .nextPC ∧ xreg i ≠ .x10 ∧ xreg i ≠ .x13 ∧ xreg i ≠ .x14 ∧ xreg i ≠ .x15 ∧ xreg i ≠ .x16) : HasWord t i v := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := ok
    unfold HasWord at *
    rw [done.keeps _ h0 h1 h2 h3 h4 h5 h6]
    exact src
  rw [addr] at mem
  have bank := h.bank.drop.push (i := 168) (w := (recordInput a.b m i).word) g
      (by decide) (by decide) fresh mem
  have top : HasWord t 2 (a.b.fp .linuxRV) := by
    have eq := keep _ _ h.sp (by decide)
    rw [childSP,show Quic.Put24.Contract.Profile.linuxRV.stack = 0 from rfl] at eq
    simpa using eq
  exact ⟨⟨⟨pc,frame⟩,top,keep _ _ (act.arena.callKeep (by decide)) (by decide),
    keep _ _ (act.ranges.callKeep (by decide)) (by decide),
    keep _ _ (act.space.callKeep (by decide)) (by decide),
    keep _ _ (act.count.callKeep (by decide)) (by decide),
    keep _ _ (act.delay.callKeep (by decide)) (by decide),
    keep _ _ (act.connection.callKeep (by decide)) (by decide)⟩,bank,
    fun v h => keep _ _ (h.callKeep (by decide)) (by decide),
    fun v h => keep _ _ (h.callKeep (by decide)) (by decide),
    fun v h => keep _ _ (h.callKeep (by decide)) (by decide)⟩

end Quic.OnAck.RISCV64
