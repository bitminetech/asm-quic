import Proofs.QuicStreamTellRISCV64UnlinkSites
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

def unlinkLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[(.read,blockPtr b x,8)]⟩,
   ⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[(.write,b.stream+304,8)]⟩]

theorem unlinkScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped .linuxRV a.b (unlinkLog a.b x) := by
  have g := e.geometry
  have rd : inside a.b.state (blockPtr a.b x) 8 := by simpa using span.field g (d := 0) (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 900;have := (fw 350).2;omega) (fw 350).1 (singleAccess
      (x := (.read,blockPtr a.b x,8)) (show reads .linuxRV a.b (blockPtr a.b x) 8 from .inl rd))) ?_
  refine Scoped.cons (g.observed (d := 354)
    (by change 354 + _ ≤ 900;have := (fw 354).2;omega) (fw 354).1 (singleAccess
      (x := (.write,a.b.stream+304,8)) (show writes .linuxRV a.b (a.b.stream+304) 8 from .inl (g.streamRead (d := 304) (by decide) (by decide))))) ?_
  exact .empty

open Quic.StreamFree.Registered (written)

theorem unlink (e : Loaded l a) (act : Active l a s unlinkPC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x))
    (span : BlockSpan a.b x) {next : Address} (link : wordAt m (blockPtr a.b x) = next) :
    ∃ t, Path engine .linuxRV a.b (unlinkLog a.b x) s t ∧ Active l a t 358 ∧
      Installed .linuxRV a.b (written m (a.b.stream+304) next) (bytes a t) (staged a) ∧
      HeadReg t (BitVec.ofNat 64 x.block) := by
  have g := e.geometry
  have rd : inside a.b.state (blockPtr a.b x) 8 := by simpa using span.field g (d := 0) (by decide)
  have wr := g.streamRead (n := 8) (d := 304) (by decide) (by decide)
  have word := (sameWord g.state rd (bank.state g)).trans link
  let u0 := s
  have p0 : At (a := a) l s 350 := act.atSite
  have ptr : HasWord s 20 (blockPtr a.b x) := base
  have addr : s.regs.get? .x20 = some (blockPtr a.b x) := ptr
  have place : reg s .x20 = blockPtr a.b x := by simp [reg,addr]
  have fit : (blockPtr a.b x).toNat+8 ≤ 2^64 := subvalid g.state rd
  have val := (mappedWord (a := a) (s := s) fit rfl).trans word
  have grant : canRead a.b (blockPtr a.b x) 8 :=
    ⟨by decide,by simpa using span.fieldAlign g (d := 0) (by decide) (by decide),.inl rd⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 20) (dst := 5) (by decide +kernel)
    (inst350 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 0 rfl
    (blockPtr a.b x) (BitVec.add_zero _) grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 350 s 5 next
  change At (a := a) l u1 354 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 350,
    fetchWidth (address l.actualEntry 350) 350,[(.read,reg s .x20,8)]⟩] s u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 5 next := word_set (validReg _ (by decide)) _
  have ptr' : HasWord u1 18 a.b.stream := act.stream.regKeep (by decide)
  have addr' : u1.regs.get? .x18 = some a.b.stream := ptr'
  have place' : reg u1 .x18 = a.b.stream := by simp [reg,addr']
  have store : canWrite a.b (a.b.stream+304) 8 :=
    ⟨by decide,g.streamAligned (d := 304) (by decide) (by decide),.inl wr⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst354 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+304) ptr' h1 304 rfl rfl store store.2.1
  let u2 := storeStep l.actualEntry 354 u1 (a.physical (a.b.stream+304)) 8 (next.setWidth (8*8))
  change At (a := a) l u2 358 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 354,
    fetchWidth (address l.actualEntry 354) 354,[(.write,reg u1 .x18+304,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place'] at r1
  have mem : bytes a u2 = written (bytes a s) (a.b.stream+304) next :=
    slot_store (off := 354) (s := u1) e ⟨store,subvalid g.state wr⟩
  have keep (i : Nat) (v : Address) (h : HasWord s i v) (ok : xreg i ≠ xreg 5) :
      HasWord u2 i v := (h.regKeep ok).storeKeep
  exact ⟨u2,r0.append r1,
    ⟨p2,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    bank.writeState g wr mem,keep 19 _ head (by decide)⟩

end Quic.StreamTell.RISCV64
