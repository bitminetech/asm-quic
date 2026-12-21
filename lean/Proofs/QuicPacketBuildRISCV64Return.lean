import Proofs.QuicPacketBuildRISCV64Publish

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV} {t : RAMMachine} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)

def successLog (b : Buffers) : List Event :=
  [⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[]⟩]

theorem successScope (e : Loaded l a) : Scoped .linuxRV a.b (successLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 486)
    (by change 486 + _ ≤ 520;have := (fw 486).2;omega) (fw 486).1 noAccess) ?_
  exact .empty

def reportLog (b : Buffers) (n : Nat) : List Event :=
  inspectLog b ++ if n = 0 then [] else publishLog b

theorem throughReport (e : Loaded l a) (c : AfterFrames l a s) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b rest
      ((reportLog a.b (payloadSize a.b (bytes a a.initial))).map Observation.step) s t ∧ AtReturn l a t := by
  obtain ⟨u,run,ready⟩ := checkCount e c
  unfold reportLog
  by_cases take : payloadSize a.b (bytes a a.initial) = 0
  · rw [if_pos take] at ready
    rw [if_pos take,List.append_nil]
    exact ⟨u,.block run (inspectScope e),ready⟩
  · rw [if_neg take] at ready
    rw [if_neg take,List.map_append]
    obtain ⟨t,put,done⟩ := publish e ready take
    exact ⟨t,.append (.block run (inspectScope e)) (.block put (publishScope e)),done⟩

def finishLog (b : Buffers) : List Event := successLog b ++ restoreLog b

theorem throughReturn (e : Loaded l a) (c : AtReturn l a s) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b rest ((finishLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ Published .linuxRV a.b (bytes a a.initial) (bytes a t) (kept a) := by
  have h := c.active
  obtain ⟨run,site⟩ := one_addi e h.atSite (src := 0) (dst := 10) (by decide +kernel)
    (inst486 s (e.controls _ h.atSite.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep l.actualEntry 486 s 10 0
  have path : Path engine .linuxRV a.b (successLog a.b) s u := by
    rw [successLog,e.located.entry]
    exact run.path
  have ready : Ready l a u := ⟨site,h.sp.regKeep (by decide),⟨c.sent.bank.value⟩⟩
  have code : HasWord u 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨t,back,regs,out,mem⟩ := epilogue e ready rest code
  rw [finishLog,List.map_append]
  refine ⟨t,.append (.block path (successScope e)) back,regs,out,?_⟩
  rw [mem]
  exact c.sent

end Quic.PacketBuild.RISCV64
