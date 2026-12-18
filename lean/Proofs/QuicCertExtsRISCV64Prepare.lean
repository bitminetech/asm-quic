import Proofs.QuicCertExtsRISCV64Held

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def prepOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 54
    | 1 => 58
    | 2 => 60
    | _ => 62
  | .item, n => match n with
    | 0 => 104
    | 1 => 108
    | 2 => 110
    | _ => 112
  | .oid, n => match n with
    | 0 => 148
    | 1 => 152
    | 2 => 154
    | _ => 156
  | .field, n => match n with
    | 0 => 304
    | 1 => 308
    | 2 => 310
    | _ => 312
  | .octets, n => match n with
    | 0 => 368
    | 1 => 372
    | 2 => 374
    | _ => 376

def limitReg : Site → Nat
  | .wrapper => 19
  | .item => 19
  | .oid => 20
  | .field => 20
  | .octets => 20

def prepLog (b : Buffers) : Site → List Event
  | .wrapper => [⟨b.entry + 54,4,[]⟩,
   ⟨b.entry + 58,2,[(.write,b.stage .linuxRV,8)]⟩,
   ⟨b.entry + 60,4,[(.write,b.slot .linuxRV 8,8)]⟩]
  | .item => [⟨b.entry + 104,4,[]⟩,
   ⟨b.entry + 108,4,[(.write,b.stage .linuxRV,8)]⟩,
   ⟨b.entry + 110,2,[(.write,b.slot .linuxRV 8,8)]⟩]
  | .oid => [⟨b.entry + 148,4,[]⟩,
   ⟨b.entry + 152,4,[(.write,b.stage .linuxRV,8)]⟩,
   ⟨b.entry + 154,2,[(.write,b.slot .linuxRV 8,8)]⟩]
  | .field => [⟨b.entry + 304,4,[]⟩,
   ⟨b.entry + 308,4,[(.write,b.stage .linuxRV,8)]⟩,
   ⟨b.entry + 310,2,[(.write,b.slot .linuxRV 8,8)]⟩]
  | .octets => [⟨b.entry + 368,4,[]⟩,
   ⟨b.entry + 372,4,[(.write,b.stage .linuxRV,8)]⟩,
   ⟨b.entry + 374,2,[(.write,b.slot .linuxRV 8,8)]⟩]

theorem prepScope (e : Loaded load a) (j : Site) :
    Scoped .linuxRV a.b (prepLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  have first := (g.slotInside (off := 0) (n := 8) (by decide) (by decide)).1
  simp [Buffers.slot] at first
  cases j
  · refine Scoped.cons (g.observed (d := 54) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 58) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.stage .linuxRV,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.stage .linuxRV,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.stage .linuxRV,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.stage .linuxRV,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 310) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.stage .linuxRV,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 374) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty


theorem prepare (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (c : Ready a s (prepOffset j 0) i n) (limit : HasWord s (limitReg j) (BitVec.ofNat 64 (i+x.size))) :
    ∃ t, Runs a (prepLog a.b j) s t ∧ Prepared a s t (prepOffset j 3) i x.size := by
  have g := e.geometry
  have h := c.active
  have b0 := (g.slotInside (off := 0) (n := 8) (by decide) (by decide)).1
  simp [Buffers.slot] at b0
  have b1 := (g.slotInside (off := 8) (n := 8) (by decide) (by decide)).1
  have p : At (a := a) load s (prepOffset j 0) := ⟨by rw [←e.entry]; exact h.pc,h.frame.1⟩
  obtain ⟨r0,p1⟩ := one_sub e p (by cases j <;> decide) (lhs := limitReg j) (rhs := 18) (dst := 5)
    (.inr (validReg _ (by cases j <;> decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ limit c.pos (by cases j <;> rfl)
  rw [spanSubtract] at r0 p1
  let u := regStep load.actualEntry (prepOffset j 0) s 5 (BitVec.ofNat 64 x.size)
  have at1 : At (a := a) load u (prepOffset j 1) := by cases j <;> exact p1
  have sp1 : HasWord u 2 (frameBase a.b) := h.stack.regKeep (by decide)
  have val : HasWord u 5 (BitVec.ofNat 64 x.size) := word_set (validReg _ (by decide)) _
  have ptr : frameBase a.b + 112 = a.b.stage .linuxRV := rfl
  have ptr8 : frameBase a.b + 120 = a.b.slot .linuxRV 8 := slotAt a.b 8
  have wr1 : canWrite a.b (a.b.stage .linuxRV) 8 :=
    ⟨.inr (.inr (.inr rfl)),g.facts.alignment,.inr b0⟩
  obtain ⟨r1,p2⟩ := one_store8 e at1 (by cases j <;> decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp1 val
    112 (by cases j <;> rfl) ptr wr1 g.facts.alignment
  let v := storeStep load.actualEntry (prepOffset j 1) u (a.physical (a.b.stage .linuxRV)) 8
    (BitVec.ofNat 64 x.size)
  have at2 : At (a := a) load v (prepOffset j 2) := by cases j <;> exact p2
  have f0 : Framed a u := h.frame.mem at1.frame rfl
  obtain ⟨f1,m1⟩ := store_at e f0 at2.frame wr1 (off := prepOffset j 1) (w := BitVec.ofNat 64 x.size) rfl
  have sp2 : HasWord v 2 (frameBase a.b) := sp1.storeKeep
  have cur : HasWord v 18 (BitVec.ofNat 64 i) := (c.pos.regKeep (by decide)).storeKeep
  have align : (a.b.slot .linuxRV 8).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have wr2 : canWrite a.b (a.b.slot .linuxRV 8) 8 := ⟨.inr (.inr (.inr rfl)),align,.inr b1⟩
  obtain ⟨r2,p3⟩ := one_store8 e at2 (by cases j <;> decide) (base := 2) (src := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp2 cur
    120 (by cases j <;> rfl) ptr8 wr2 align
  let t := storeStep load.actualEntry (prepOffset j 2) v (a.physical (a.b.slot .linuxRV 8)) 8
    (BitVec.ofNat 64 i)
  have at3 : At (a := a) load t (prepOffset j 3) := by cases j <;> exact p3
  obtain ⟨f2,m2⟩ := store_at e f1 at3.frame wr2 (off := prepOffset j 2) (w := BitVec.ofNat 64 i) rfl
  have eq : bytes a t = descriptor .linuxRV a.b (bytes a s) i x.size := by
    rw [m2,m1];rfl
  obtain ⟨work,args⟩ := descriptorOk g (bytes a s) i x.size
  rw [←eq] at work args
  have kept : Kept s t := by
    constructor <;> intro z hz <;> exact (hz.regKeep (dst := 5) (by decide)).storeKeep.storeKeep
  have pc : t.regs.get? .PC = some (address a.b.entry (prepOffset j 3)) := by
    rw [e.link.current];exact at3.pc
  refine ⟨t,?_,kept.live h pc f2 (bank_update e h.bank work.localChange),kept,args,eq⟩
  have path := r0.append (r1.append r2)
  have see1 : reg u .x2 = frameBase a.b := by
    have val : u.regs.get? .x2 = some (frameBase a.b) := sp1
    simp [reg,val]
  have see2 : reg v .x2 = frameBase a.b := by
    have val : v.regs.get? .x2 = some (frameBase a.b) := sp2
    simp [reg,val]
  cases j <;> simp only [prepOffset,observe,e.width,List.cons_append,List.nil_append,see1,see2,ptr,ptr8] at path <;>
    unfold prepLog <;> rw [e.link.current] <;> exact path

end Quic.CertExts.RISCV64
