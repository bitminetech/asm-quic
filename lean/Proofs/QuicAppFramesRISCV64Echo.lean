import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64EchoEntry

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.Put24.Contract (Profile)
variable {start i n : Nat}



def echoLog (b : Buffers) (n : Nat) :=
  echoEntryLog b n ++ echoLoopLog b n 0 8 ++
    [⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩]

theorem echo (e : Loaded l a) (h : Active l a s 198 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    {w : Address} (challenge : wordAt m (a.b.connection+2376) = w)
    (fit : n+9 ≤ a.b.q.room) :
    ∃ t m', Path engine .linuxRV a.b (echoLog a.b n) s t ∧
      Active l a t 236 (n+9) ∧ Placed m m' (a.b.atByte n) (27 :: echoBytes w) ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) ∧
      Scoped .linuxRV a.b (echoLog a.b n) := by
  have g := e.geometry
  obtain ⟨u,first,ready,put,scope⟩ := echoEntry e h fit
  have input : wordAt (bytes a u) (a.b.connection+2376) = w := by
    refine (sameWord g.state g.echoRead ?_).trans ((bank.connectionWord g (d := 2376) (by decide)).trans challenge)
    intro v hv
    exact g.outsideWire (n := n) (xs := [27]) (by change n + 1 ≤ _;omega) put.single v
      ((List.pairwise_cons.mp g.apart).1 a.b.wire (by simp) v hv)
  obtain ⟨v,steps,last,body,area⟩ := echoLoop e (n := 8) ready input
  have act := last.active
  obtain ⟨r,p⟩ := one_add e act.atSite (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
    (inst234 v (e.controls _ act.atSite.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl last.dest rfl
  rw [show (0 : Address) + fieldDest a.b (n+1) 8 = a.b.atByte (n+9) by
    simp [fieldDest,Nat.add_assoc]] at p r
  let t := regStep l.actualEntry 234 v 19 (a.b.atByte (n+9))
  change At (a := a) l t 236 at p
  have next : Active l a t 236 (n+9) :=
    ⟨p,act.sp.regKeep (by decide),act.arena.regKeep (by decide),act.packet.regKeep (by decide),
      act.connection.regKeep (by decide),word_set (validReg _ (by decide)) _,act.limit.regKeep (by decide),
      act.report.regKeep (by decide),act.space.regKeep (by decide),act.start.regKeep (by decide)⟩
  have all : Placed (bytes a s) (bytes a t) (a.b.atByte n) (27 :: echoBytes w) :=
    placedAppend g (xs := [27]) (ys := echoBytes w) put.single body (by simpa using fit)
  obtain ⟨m',placed,kept⟩ := bank.placed g (by simpa using fit) all
  refine ⟨t,m',?_,next,placed,kept,Scoped.append (scope.append area) ?_⟩
  · refine Path.append (first.append steps) ?_
    rw [e.located.entry];exact r.path
  have fw : 0 < fetchWidth (address a.b.entry 234) 234 ∧ fetchWidth (address a.b.entry 234) 234 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  exact Scoped.cons (g.observed (d := 234) (by change 234 + _ ≤ 774;omega) fw.1 noAccess) .empty

end Quic.AppFrames.RISCV64
