import Proofs.QuicOnAckRISCV64TimerPublic

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


variable {t : RAMMachine} {es : TimerEvents} {h : TimerStart a s}
  {placement : TimerPlacement a.calls} {e : Loaded l a}

theorem TimerResult.back (result : TimerResult h e placement m es t)
    (bank : Installed .linuxRV a.b m (bytes a s) (saved a.initial))
    : Ending (origin := t) l a t ∧
      Installed .linuxRV a.b (rearmed a.b m) (bytes a t) (saved a.initial) := by
  have kept := result.view bank
  have ready : Saved .linuxRV a.b (bytes a t) (saved a.initial) := ⟨kept.value⟩
  refine ⟨⟨⟨?_,result.fixed⟩,?_,ready⟩,kept⟩
  · rw [← e.located.entry];exact result.pc
  · exact result.abi.1.trans (congrArg some (BitVec.sub_zero _))

theorem finishNested {origin : RAMMachine} (e : Loaded l a) (h : Ending (origin := origin) l a s) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((endLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ bytes a t = bytes a s := by
  obtain ⟨run,pc⟩ := one_addi e h.pc (src := 0) (dst := 10) (by decide +kernel)
    (inst720 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep l.actualEntry 720 s 10 0
  have path : Path engine .linuxRV a.b (successLog a.b) s u := by
    have r0 := run.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 720,
      fetchWidth (address l.actualEntry 720) 720,[]⟩] s u at r0
    rw [← e.located.entry] at r0
    exact r0
  have ready : Ready (origin := origin) l a u := ⟨pc,h.sp.regKeep (by decide),h.bank⟩
  have status : HasWord u 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨t,route,done,zero,same⟩ := epilogue e ready c status
  unfold endLog
  rw [List.map_append]
  exact ⟨t,.append (.block path (successScope e)) route,done,zero,same⟩


end Quic.OnAck.RISCV64
