import Proofs.QuicTPReadRISCV64TokenStage
import Proofs.QuicTPReadTokenByte

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenSpillLog (b : Buffers) : List Event :=
  [⟨address b.entry 636,fetchWidth (address b.entry 636) 636,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 638,fetchWidth (address b.entry 638) 638,[]⟩,
   ⟨address b.entry 640,fetchWidth (address b.entry 640) 640,[(.write,cell .linuxRV b 168,8)]⟩]

theorem tokenSpillScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenSpillLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 636)
    (by change 636 + _ ≤ 1088;have := (fw 636).2;omega) (fw 636).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 160) 8 from
        .inr (g.frameWord (off := 160) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 638)
    (by change 638 + _ ≤ 1088;have := (fw 638).2;omega) (fw 638).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by change 640 + _ ≤ 1088;have := (fw 640).2;omega) (fw 640).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 168,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 168) 8 from
        .inr (g.frameWord (off := 168) (by decide) (by decide))))) ?_
  exact .empty

theorem tokenSpill (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 636 cur wire q 2) (dst : HasWord s 10 (tokenBase .linuxRV a.b))
    (src : HasWord s 11 cur) (size : HasWord s 12 16) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((tokenSpillLog a.b).map Observation.step) s t ∧
      MarkedAt l a t 642 cur wire q 2 ∧ HasWord t 10 (tokenBase .linuxRV a.b) ∧
      HasWord t 11 cur ∧ HasWord t 24 last ∧
      wordAt (bytes a t) (cell .linuxRV a.b 160) = 16 ∧
      wordAt (bytes a t) (cell .linuxRV a.b 168) = tokenBase .linuxRV a.b + 16 := by
  have g := e.geometry
  have ok := wordSlot (a := a) g (d := 160) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e h.pc (base := 2) (src := 12) (by decide +kernel)
    (tokenMoveDecode3 s (e.controls _ h.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) h.sp size 160 rfl rfl ok.1 ok.1.2.1
  let u := storeStep l.actualEntry 636 s (a.physical (cell .linuxRV a.b 160))
    8 ((16 : Address).setWidth (8*8))
  change At (a := a) l u 638 at p1
  have store : bytes a u = written (bytes a s) (cell .linuxRV a.b 160) 16 := slot_store e ok
  obtain ⟨mem,count⟩ := h.mem.spill g (d := 160) (by decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have target : HasWord u 10 (tokenBase .linuxRV a.b) := dst.storeKeep
  have num : HasWord u 12 16 := size.storeKeep
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 12) (rhs := 10) (dst := 12) (by decide +kernel)
    (tokenMoveDecode4 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ num target rfl
  rw [BitVec.add_comm (16 : Address) (tokenBase .linuxRV a.b)] at r1 p2
  let w := regStep l.actualEntry 638 u 12 (tokenBase .linuxRV a.b + 16)
  change At (a := a) l w 640 at p2
  have stop : HasWord w 12 (tokenBase .linuxRV a.b + 16) := word_set (validReg _ (by decide)) _
  have sp : HasWord w 2 (a.b.fp .linuxRV) := (h.sp.storeKeep).regKeep (by decide)
  have ok' := wordSlot (a := a) g (d := 168) (by decide) (by decide)
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (by decide +kernel)
    (tokenMoveDecode5 w (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 168) sp stop 168 rfl rfl ok'.1 ok'.1.2.1
  let t := storeStep l.actualEntry 640 w (a.physical (cell .linuxRV a.b 168))
    8 ((tokenBase .linuxRV a.b + 16).setWidth (8*8))
  change At (a := a) l t 642 at p3
  have store' : bytes a t = written (bytes a u) (cell .linuxRV a.b 168)
      (tokenBase .linuxRV a.b + 16) := by
    have eq : bytes a w = bytes a u := bytes_mem_congr rfl
    rw [← eq]
    exact slot_store e ok'
  obtain ⟨mem',endWord⟩ := mem.spill g (d := 168) (by decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store'
  have count' : wordAt (bytes a t) (cell .linuxRV a.b 160) = 16 := by
    rw [store',Quic.StreamFree.Registered.wordPreserved _ _ _ _ (by
      rw [g.cellPos (d := 160) (by decide),g.cellPos (d := 168) (by decide)];omega),count]
  have log : [observe (address l.actualEntry 636) 636 s,observe (address l.actualEntry 638) 638 u,
      observe (address l.actualEntry 640) 640 w] = tokenSpillLog a.b := by
    rw [← e.located.entry]
    simp [observe,tokenSpillLog,cell,reg2 h.sp,reg2 sp,address]
  have path := (r0.path.append r1.path).append r2.path
  change Path engine .linuxRV a.b [_,_,_] s t at path
  rw [log] at path
  refine ⟨t,.block path (tokenSpillScope e),⟨p3,sp.storeKeep,?_,?_,?_,?_,mem'⟩,
    ?_,?_,?_,count',endWord⟩
  all_goals apply HasWord.storeKeep;apply HasWord.regKeep _ (by decide);apply HasWord.storeKeep
  all_goals first | exact h.conn | exact h.cursor | exact h.stop | exact h.seen | exact dst | exact src | exact finish

end Quic.TPRead.RISCV64
