import Proofs.QuicStreamTellReleaseReady
import Proofs.QuicStreamTellRISCV64RunNotices
import Proofs.QuicStreamTellRISCV64CreditSites
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

def creditSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 718,fetchWidth (address b.entry 718) 718,[]⟩,
   ⟨address b.entry 722,fetchWidth (address b.entry 722) 722,[]⟩,
   ⟨address b.entry 724,fetchWidth (address b.entry 724) 724,[]⟩]

theorem creditSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (creditSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 718)
    (by change 718 + _ ≤ 900;have := (fw 718).2;omega) (fw 718).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 722)
    (by change 722 + _ ≤ 900;have := (fw 722).2;omega) (fw 722).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 724)
    (by change 724 + _ ≤ 900;have := (fw 724).2;omega) (fw 724).1 noAccess) ?_
  exact .empty

theorem setupCredit (e : Loaded l a) (act : Active l a s (afterLate .ack)) :
    ∃ t, Path engine .linuxRV a.b (creditSetupLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧ Active l a t (callOffset .credit) ∧
      HasWord t 10 (a.b.arena+16) ∧
      HasWord t 11 (a.b.connection) ∧
      HasWord t 12 (a.b.stream) := by
  let u0 := s
  have p0 : At (a := a) l u0 718 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 718) p0 (src := 25) (dst := 10) (by decide +kernel)
    (inst718 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.arena 16 rfl
  let u1 := regStep l.actualEntry 718 u0 10 (a.b.arena+16)
  change At (a := a) l u1 722 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 718,
    fetchWidth (address l.actualEntry 718) 718,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (a.b.arena+16) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 9) (dst := 11) (by decide +kernel)
    (inst722 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (act.connection.regKeep (dst := 10) (by decide)) rfl
  rw [show (0 : Address) + a.b.connection = a.b.connection by simp] at mv1 p2
  let u2 := regStep l.actualEntry 722 u1 11 (a.b.connection)
  change At (a := a) l u2 724 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 722,
    fetchWidth (address l.actualEntry 722) 722,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 18) (dst := 12) (by decide +kernel)
    (inst724 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ((act.stream.regKeep (dst := 10) (by decide)).regKeep (dst := 11) (by decide)) rfl
  rw [show (0 : Address) + a.b.stream = a.b.stream by simp] at mv2 p3
  let u3 := regStep l.actualEntry 724 u2 12 (a.b.stream)
  change At (a := a) l u3 726 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 724,
    fetchWidth (address l.actualEntry 724) 724,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 12 (a.b.stream) := word_set (validReg _ (by decide)) _
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 10 ∧ xreg j ≠ xreg 11 ∧ xreg j ≠ xreg 12) :
      HasWord u3 j val := (((h.regKeep (dst := 10) ok.1).regKeep (dst := 11) ok.2.1).regKeep (dst := 12) ok.2.2)
  exact ⟨u3,r0.append (r1.append r2),rfl,
    ⟨p3,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    (h1.regKeep (dst := 11) (by decide)).regKeep (by decide),h2.regKeep (by decide),h3⟩

def updateLog (a : Invocation) (rest : Children RAMMachine) (log : CreditLog) :=
  (creditSetupLog a.b).map Observation.step ++ creditLog a rest log

theorem runCredit (e : Loaded l a) (z : CreditImage a) (rest : Children RAMMachine)
    (act : Active l a s (afterLate .ack))
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) :
    ∃ log t, Route engine .linuxRV a.b (creditChildren a rest) (updateLog a rest log) s t ∧
      Active l a t (callOffset .credit + 4) ∧
      Installed .linuxRV a.b (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        (bytes a t) (staged a) ∧
      ReleaseReady a.b initial (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        start q (credited q state) tx top ∧ CreditSeen a q state log := by
  obtain ⟨u,path,same,next,cfg,conn,str⟩ := setupCredit e act
  rw [← same] at bank
  obtain ⟨log,t,run,live,stored,seen⟩ := publishCredit e z rest next bank cfg conn str ok.fields ok.valid.credit
  exact ⟨log,t,(Route.block path (creditSetupScope e)).append run,live,stored,ok.credited e.geometry,seen⟩

end Quic.StreamTell.RISCV64
