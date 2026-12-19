import Proofs.QuicTPReadRISCV64Initial
import Proofs.QuicTPReadRISCV64Exit
import Proofs.QuicTPReadRestore
import Expected.QuicTPReadRISCV64ABI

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


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  pc : At (a := a) l s 1056
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+1056,fetchWidth (address b.entry 1056) 1056,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+1058,fetchWidth (address b.entry 1058) 1058,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+1060,fetchWidth (address b.entry 1060) 1060,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+1062,fetchWidth (address b.entry 1062) 1062,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+1064,fetchWidth (address b.entry 1064) 1064,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+1066,fetchWidth (address b.entry 1066) 1066,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+1068,fetchWidth (address b.entry 1068) 1068,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+1070,fetchWidth (address b.entry 1070) 1070,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+1072,fetchWidth (address b.entry 1072) 1072,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+1074,fetchWidth (address b.entry 1074) 1074,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+1076,fetchWidth (address b.entry 1076) 1076,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+1078,fetchWidth (address b.entry 1078) 1078,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+1080,fetchWidth (address b.entry 1080) 1080,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+1082,fetchWidth (address b.entry 1082) 1082,[]⟩,
   ⟨b.entry+1084,fetchWidth (address b.entry 1084) 1084,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 1056) (d := 0) (by change 1056 + _ ≤ 1088;have := (fw 1056).2;omega) (fw 1056).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1058) (d := 8) (by change 1058 + _ ≤ 1088;have := (fw 1058).2;omega) (fw 1058).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1060) (d := 16) (by change 1060 + _ ≤ 1088;have := (fw 1060).2;omega) (fw 1060).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1062) (d := 24) (by change 1062 + _ ≤ 1088;have := (fw 1062).2;omega) (fw 1062).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1064) (d := 32) (by change 1064 + _ ≤ 1088;have := (fw 1064).2;omega) (fw 1064).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1066) (d := 40) (by change 1066 + _ ≤ 1088;have := (fw 1066).2;omega) (fw 1066).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1068) (d := 48) (by change 1068 + _ ≤ 1088;have := (fw 1068).2;omega) (fw 1068).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1070) (d := 56) (by change 1070 + _ ≤ 1088;have := (fw 1070).2;omega) (fw 1070).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1072) (d := 64) (by change 1072 + _ ≤ 1088;have := (fw 1072).2;omega) (fw 1072).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1074) (d := 72) (by change 1074 + _ ≤ 1088;have := (fw 1074).2;omega) (fw 1074).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1076) (d := 80) (by change 1076 + _ ≤ 1088;have := (fw 1076).2;omega) (fw 1076).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1078) (d := 88) (by change 1078 + _ ≤ 1088;have := (fw 1078).2;omega) (fw 1078).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1080) (d := 96) (by change 1080 + _ ≤ 1088;have := (fw 1080).2;omega) (fw 1080).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1082) (by change 1082 + _ ≤ 1088;have := (fw 1082).2;omega) (fw 1082).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1084) (by change 1084 + _ ≤ 1088;have := (fw 1084).2;omega) (fw 1084).1 noAccess) ?_
  exact Scoped.empty

def errorEvent (b : Buffers) : Event := ⟨address b.entry 1054,fetchWidth (address b.entry 1054) 1054,[]⟩

theorem failStatus {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a)
    (h : LoopAt l a s 1054 cur wire q) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c [.step (errorEvent a.b)] s t ∧
      Ready l a t ∧ HasWord t 10 8 ∧ bytes a t = bytes a s := by
  obtain ⟨run,pc⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (atExit0 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 8
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  have fw : 0 < fetchWidth (address a.b.entry 1054) 1054 ∧ fetchWidth (address a.b.entry 1054) 1054 ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have scope : Scoped .linuxRV a.b [errorEvent a.b] :=
    .cons (e.geometry.observed (d := 1054) (by change 1054+_ ≤ 1088;have := fw.2;omega) fw.1 noAccess) .empty
  have log : observe (address l.actualEntry 1054) 1054 s = errorEvent a.b := by
    rw [errorEvent,e.located.entry];rfl
  rw [log] at run
  exact ⟨_,.block run.path scope,⟨pc,h.sp.regKeep (by decide),h.mem.words.saved⟩,
    word_set (validReg _ (by decide)) _,rfl⟩

end Quic.TPRead.RISCV64
