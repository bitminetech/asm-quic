import Proofs.QuicStreamTellRISCV64CommitSites
import Proofs.QuicStreamTellOutput

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.StreamFree.Registered (written wordAt)

def publishLog (b : Buffers) : List Event :=
  [⟨address b.entry 864,fetchWidth (address b.entry 864) 864,[(.write,b.freed,8)]⟩,
   ⟨address b.entry 868,fetchWidth (address b.entry 868) 868,[]⟩]

theorem publishScope (e : Loaded l a) : Scoped .linuxRV a.b (publishLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 864)
    (by change 864 + _ ≤ 900;have := (fw 864).2;omega) (fw 864).1 (singleAccess
      (x := (.write,a.b.freed,8)) (g.outputWrite))) ?_
  refine Scoped.cons (g.observed (d := 868)
    (by change 868 + _ ≤ 900;have := (fw 868).2;omega) (fw 868).1 noAccess) ?_
  exact .empty

structure AtReturn (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (w : Address) : Prop where
  pc : At (a := a) l s 864
  sp : HasWord s 2 (a.b.fp .linuxRV)
  dest : HasWord s 24 a.b.freed
  value : HasWord s 10 w
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

theorem throughReturn {w : Address} (e : Loaded l a)
    (h : AtReturn l a s w) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b rest
        (((publishLog a.b) ++ restoreLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ bytes a t = written (bytes a s) a.b.freed w := by
  have g := e.geometry
  have savedAfter := h.bank.publish g w (by
    intro i x hi
    simp [saved] at hi
    change i+8 ≤ 176
    rcases hi with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
  have ok : canWrite a.b a.b.freed 8 ∧ a.b.freed.toNat + 8 ≤ 2^64 :=
    ⟨⟨by decide,g.aligned _ (by simp),g.outputWrite⟩,g.output⟩
  obtain ⟨run,site⟩ := one_store8 e h.pc (base := 24) (src := 10) (by decide +kernel)
    (inst864 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ a.b.freed h.dest h.value 0 rfl (by change a.b.freed + 0 = _;simp) ok.1 ok.1.2.1
  let u := storeStep l.actualEntry 864 s (a.physical a.b.freed) 8 (w.setWidth (8*8))
  change At (a := a) l u 868 at site
  have r0 := run.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 864,fetchWidth (address l.actualEntry 864) 864,
    [(.write,reg s .x24,8)]⟩] s u at r0
  have ptr : reg s .x24 = a.b.freed := by
    have a24 : s.regs.get? .x24 = some a.b.freed := h.dest
    simp [reg,a24]
  rw [ptr,← e.located.entry] at r0
  have m : bytes a u = written (bytes a s) a.b.freed w := slot_store (off := 864) e ok
  obtain ⟨run1,pc⟩ := one_addi e site (src := 0) (dst := 10) (by decide +kernel)
    (inst868 u (e.controls _ site.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let z := regStep l.actualEntry 868 u 10 0
  have r1 := run1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 868,fetchWidth (address l.actualEntry 868) 868,[]⟩] u z at r1
  rw [← e.located.entry] at r1
  have path : Path engine .linuxRV a.b (publishLog a.b) s z := r0.append r1
  have su : HasWord u 2 (a.b.fp .linuxRV) := h.sp.storeKeep
  have ready : Ready l a z :=
    ⟨pc,su.regKeep (by decide),by change Saved _ _ (bytes a u) _;rw [m];exact savedAfter⟩
  have code : HasWord z 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨t,back,regs,out,mem⟩ := epilogue e ready rest code
  rw [List.map_append]
  refine ⟨t,.append (.block path (publishScope e)) back,regs,out,?_⟩
  rw [mem]
  exact m

end Quic.StreamTell.RISCV64
