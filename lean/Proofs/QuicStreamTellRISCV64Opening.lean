import Proofs.QuicStreamTellRISCV64Decision
import Proofs.QuicStreamTellRISCV64OpenGate
import Proofs.QuicStreamTellUnchanged
import Proofs.QuicStreamTellRISCV64Deferred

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

variable {m : Bytes} {mode : OpenMode}

def zeroLog (b : Buffers) : List Event :=
  [⟨address b.entry 862,fetchWidth (address b.entry 862) 862,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped .linuxRV a.b (zeroLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 862)
    (by change 862 + _ ≤ 900;have := (fw 862).2;omega) (fw 862).1 noAccess) ?_
  exact .empty


def finishZeroLog (b : Buffers) :=
  zeroLog b ++ (publishLog b ++ restoreLog b)

theorem throughZero (e : Loaded l a) (c : Children RAMMachine)
    (act : Active l a s 862) (bank : Installed .linuxRV a.b m (bytes a s) (staged a)) :
    ∃ t, Route engine .linuxRV a.b c ((finishZeroLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ Unchanged .linuxRV a.b m (bytes a t) := by
  have p12 := act.atSite
  obtain ⟨mv,p13⟩ := one_addi e p12 (src := 0) (dst := 10) (by decide +kernel)
    (inst862 s (e.controls _ p12.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep l.actualEntry 862 s 10 0
  change At (a := a) l u 864 at p13
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 862,
    fetchWidth (address l.actualEntry 862) 862,[]⟩] s u at path
  rw [← e.located.entry] at path
  have ready : AtReturn l a u 0 := by
    refine ⟨p13,?_,?_,word_set (validReg _ (by decide)) _,?_⟩
    · apply HasWord.regKeep _ (by decide);exact act.sp
    · apply HasWord.regKeep _ (by decide);exact act.freed
    · exact ⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ mem)⟩
  obtain ⟨t,last,regs,code,out⟩ := throughReturn e ready c
  refine ⟨t,?_,regs,code,bank.zero out⟩
  rw [finishZeroLog,List.map_append]
  exact (Route.block path (zeroScope e)).append last

def openingLog (b : Buffers) (mode : OpenMode) : List Event :=
  (⟨b.entry,fetchWidth b.entry 0,[]⟩ :: initLog b) ++
    (prepareLog b ++ (if mode = .assigned then assignedLog b else peerLog b))

theorem openingGate (e : Loaded l a) (c : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (ok : Opening mode) :
    ∃ t, Route engine .linuxRV a.b c ((openingLog a.b mode).map Observation.step) a.initial t ∧
      Active l a t (roomStart .opened) ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) := by
  rw [openingLog,List.map_append,List.map_cons]
  rcases ok with rfl|rfl
  · rw [if_pos rfl]
    obtain ⟨s,t,beg,body,bank,act⟩ := assignedGate e c h
    exact ⟨t,beg.append (.block body ((prepareScope e).append (assignedScope e))),act,bank⟩
  · rw [if_neg (by decide)]
    obtain ⟨s,t,beg,body,bank,act⟩ := peerGate e c h
    exact ⟨t,beg.append (.block body ((prepareScope e).append (peerScope e))),act,bank⟩

theorem openingDecision (e : Loaded l a) (image : RoomImage a) (rest : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (ok : Opening mode) :
    ∃ log t, Route engine .linuxRV a.b (roomChildren a rest)
        (((openingLog a.b mode).map Observation.step) ++ decisionLog a .opened rest log) a.initial t ∧
      Active l a t (checkedPC .opened (room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue))) ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧ CheckedRoom a .opened log := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨s,pre,act,bank⟩ := openingGate e (roomChildren a rest) h ok
  obtain ⟨log,t,dec,ready,after,_,_,_,seen⟩ := checkRoom e image rest act (input.source e.geometry) bank
    (by exact List.mem_cons_self)
    (by simp [staged,saved,sharedOffset])
  exact ⟨log,t,pre.append dec,ready,after,seen⟩

end Quic.StreamTell.RISCV64
