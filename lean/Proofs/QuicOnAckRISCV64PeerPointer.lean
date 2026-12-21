import Proofs.QuicOnAckRISCV64AskPeer
import Proofs.QuicOnAckRISCV64Compare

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

variable {origin : RAMMachine}
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

structure Late (a : Invocation) (q : Request) (m : Bytes) (s : RAMMachine) (i : Nat) (l : Load .linuxRV) (origin : RAMMachine) : Prop where
  active : Active (origin := origin) l a q s i
  bank : Installed .linuxRV a.b m (bytes a s) (saved a.initial)

theorem Sweep.late (h : Sweep (origin := origin) l a q k m u z s i) : Late a q u s i l origin :=
  ⟨h.active,h.savedBank⟩

def peerPointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 688,fetchWidth (address b.entry 688) 688,[(.read,cell .linuxRV b 184,8)]⟩,
   ⟨address b.entry 690,fetchWidth (address b.entry 690) 690,[]⟩]

theorem peerPointerScope (e : Loaded l a) : Scoped .linuxRV a.b (peerPointerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 688)
    (by change 688 + _ ≤ 752;have := (fw 688).2;omega) (fw 688).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 184,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 184) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 690)
    (by change 690 + _ ≤ 752;have := (fw 690).2;omega) (fw 690).1 noAccess) ?_
  exact .empty


theorem peerPointer (e : Loaded l a) (act : Active (origin := origin) l a q s 688)
    (bank : Installed .linuxRV a.b u (bytes a s) ((184,SpaceID.evidence.offset)::saved a.initial)) :
    ∃ t, Path engine .linuxRV a.b (peerPointerLog a.b) s t ∧
      Late a q u t 692 l origin ∧ HasWord t 10 (SpaceID.evidence.ptr a.b) := by
  have g := e.geometry
  have loc := g.frameWord (off := 184) (w := 8) (by decide) (by decide)
  have fit0 := subvalid g.scratch loc
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 688 := act.atSite
  have src0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have base0 : reg u0 .x2 = a.b.fp .linuxRV := by
    change u0.regs.get? .x2 = some (a.b.fp .linuxRV) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (cell .linuxRV a.b 184) 8 := ⟨by decide,g.cellAlign (d := 184) (by decide) (by decide),.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) loc)))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 184) 8 = SpaceID.evidence.offset :=
    (mappedWord fit0 rfl).trans (bank.value _ _ List.mem_cons_self)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst688 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 184 rfl (cell .linuxRV a.b 184) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 688 u0 10 (SpaceID.evidence.offset)
  change At (origin := origin) (a := a) l u1 690 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 688,
    fetchWidth (address l.actualEntry 688) 688,[(.read,reg u0 .x2+184,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 10 (SpaceID.evidence.offset) := word_set (validReg _ (by decide)) _
  have conn : HasWord u1 9 a.b.connection := act.connection.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst690 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 conn rfl
  rw [BitVec.add_comm SpaceID.evidence.offset a.b.connection] at mv1 p2
  let u2 := regStep l.actualEntry 690 u1 10 (SpaceID.evidence.ptr a.b)
  change At (origin := origin) (a := a) l u2 692 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 690,
    fetchWidth (address l.actualEntry 690) 690,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (SpaceID.evidence.ptr a.b) := word_set (validReg _ (by decide)) _
  refine ⟨u2,r0.append r1,⟨⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,bank.drop⟩,h2⟩
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection

end Quic.OnAck.RISCV64
