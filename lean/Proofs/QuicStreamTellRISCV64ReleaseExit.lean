import Proofs.QuicStreamTellFlagged
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64ReleaseSetup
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

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

def oneLog (b : Buffers) : List Event :=
  [⟨address b.entry 858,fetchWidth (address b.entry 858) 858,[]⟩,
   ⟨address b.entry 860,fetchWidth (address b.entry 860) 860,[]⟩]

theorem oneScope (e : Loaded l a) : Scoped .linuxRV a.b (oneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 858)
    (by change 858 + _ ≤ 900;have := (fw 858).2;omega) (fw 858).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 860)
    (by change 860 + _ ≤ 900;have := (fw 860).2;omega) (fw 860).1 noAccess) ?_
  exact .empty

structure AtOne (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  atSite : At (a := a) l s 858
  sp : HasWord s 2 (a.b.fp .linuxRV)
  freed : HasWord s 24 a.b.freed

def finishOneLog (b : Buffers) :=
  oneLog b ++ (publishLog b ++ restoreLog b)

theorem throughOne (e : Loaded l a) (c : Children RAMMachine)
    (act : AtOne l a s) (bank : Installed .linuxRV a.b m (bytes a s) (staged a)) :
    ∃ t, Route engine .linuxRV a.b c ((finishOneLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ Flagged .linuxRV a.b m (bytes a t) true := by
  obtain ⟨mv,next⟩ := one_addi e act.atSite (src := 0) (dst := 10) (by decide +kernel)
    (inst858 s (e.controls _ act.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep l.actualEntry 858 s 10 1
  change At (a := a) l u 860 at next
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 858,
    fetchWidth (address l.actualEntry 858) 858,[]⟩] s u at path
  obtain ⟨jump,atEnd⟩ := one_jal e (dest := 864) next (by decide +kernel)
    (inst860 u (e.controls _ next.frame).2.1) 4 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have both := path.append jump.path
  have log : [⟨address l.actualEntry 858,fetchWidth (address l.actualEntry 858) 858,[]⟩] ++
      [observe (address l.actualEntry 860) 860 u] = oneLog a.b := by rw [← e.located.entry];rfl
  rw [log] at both
  have val : HasWord u 10 1 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have arg : HasWord u 24 a.b.freed := act.freed.regKeep (by decide)
  have ready : AtReturn l a _ 1 :=
    ⟨atEnd,jump_keeps sp (by decide) (by decide),jump_keeps arg (by decide) (by decide),
      jump_keeps val (by decide) (by decide),⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ mem)⟩⟩
  obtain ⟨t,last,regs,code,out⟩ := throughReturn e ready c
  refine ⟨t,?_,regs,code,bank.one out⟩
  rw [finishOneLog,List.map_append]
  exact (Route.block both (oneScope e)).append last

end Quic.StreamTell.RISCV64
