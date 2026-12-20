import Proofs.QuicOnClientHelloRISCV64CertifyReader

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {r : ReaderPlan .linuxRV} {lo : Address} {xs : Wire}

def launchLog (b : Buffers) : List Event :=
  [⟨address b.entry 1388,fetchWidth (address b.entry 1388) 1388,[(.read,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 1390,fetchWidth (address b.entry 1390) 1390,[(.read,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 1392,fetchWidth (address b.entry 1392) 1392,[]⟩]

theorem launchScope (e : Loaded l a) : Scoped .linuxRV a.b (launchLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1388)
    (by change 1388 + _ ≤ 1482;have := (fw 1388).2;omega) (fw 1388).1 (singleAccess (x := (.read,cell .linuxRV a.b 152,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 152) 8 from .inr (.inr (.inl (g.frameRead (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1390)
    (by change 1390 + _ ≤ 1482;have := (fw 1390).2;omega) (fw 1390).1 (singleAccess (x := (.read,cell .linuxRV a.b 160,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 160) 8 from .inr (.inr (.inl (g.frameRead (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1392)
    (by change 1392 + _ ≤ 1482;have := (fw 1392).2;omega) (fw 1392).1 noAccess) ?_
  exact .empty

structure Carried (a : Invocation) (s : RAMMachine) (choice : Selection) : Prop where
  tls : HasWord s 18 a.b.tls
  key : HasWord s 22 (keyWord a.b choice)
  group : HasWord s 24 (groupWord choice)
  length : HasWord s 23 (lengthWord choice)

theorem launch {choice : Selection} (e : Loaded l a) (z : ReaderImage a r)
    (h : Selected l a s lo xs choice) :
    ∃ t, Route engine .linuxRV a.b (children a r)
      ((launchLog a.b).map Observation.step) s t ∧ Calling a r t lo xs ∧ Carried a t choice := by
  have f := h.exit
  have target := readerTarget e.located e.link e.incoming.1
  obtain ⟨arg,limit⟩ := h.params
  obtain ⟨tail,span⟩ := h.data
  have data0 : mappedBytes (mapping a s) (cell .linuxRV a.b 152) 8 = lo := by
    rw [mappedWord (a := a) (s := s) (e.geometry.frameFit (d := 152) (by decide)) rfl]
    exact arg
  obtain ⟨r0,p1⟩ := one_load8 e f.pc (src := 2) (dst := 10) (by decide +kernel)
    (inst1388 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ f.sp 152 rfl
    (cell .linuxRV a.b 152) rfl
    ⟨by decide,(wordSlot e.geometry (d := 152) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 152) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data0] at r0 p1
  let u := regStep l.actualEntry 1388 s 10 lo
  change At (a := a) l u 1390 at p1
  have sp1 : HasWord u 2 (a.b.fp .linuxRV) := f.sp.regKeep (by decide)
  have same1 : bytes a u = bytes a s := bytes_mem_congr rfl
  have data1 : mappedBytes (mapping a u) (cell .linuxRV a.b 160) 8 = (endOf lo xs) := by
    rw [mappedWord (a := a) (s := u) (e.geometry.frameFit (d := 160) (by decide)) rfl,same1]
    exact limit
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 11) (by decide +kernel)
    (inst1390 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 160 rfl
    (cell .linuxRV a.b 160) rfl
    ⟨by decide,(wordSlot e.geometry (d := 160) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 160) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data1] at r1 p2
  let w := regStep l.actualEntry 1390 u 11 (endOf lo xs)
  change At (a := a) l w 1392 at p2
  have align : (a.b.child .params).toNat % 4 = 0 := by
    rw [readerBase e.located,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have dest : (buffers a).entry + BitVec.ofNat 64 1392 + sign_extend (m := 64) (-7376#21) =
      a.b.child .params := by rw [target,BitVec.add_assoc];rfl
  obtain ⟨r2,pc,fr,ret⟩ := one_call e p2 (by decide +kernel) rfl
    (inst1392 w (e.controls _ p2.frame).2.2) (-7376) rfl _ dest align
  let t := callStep l.actualEntry 1392 (a.b.child .params) w
  have path : Path engine .linuxRV a.b (launchLog a.b) s t := by
    unfold launchLog
    rw [e.located.entry]
    rw [show cell .linuxRV a.b 152 = reg s .x2 + 152 by rw [reg2 f.sp];rfl,
        show cell .linuxRV a.b 160 = reg u .x2 + 160 by rw [reg2 sp1];rfl]
    exact r0.path.append (r1.path.append r2.path)
  have same : bytes a t = bytes a s := bytes_mem_congr rfl
  have a0 : HasWord t 10 lo := by
    apply HasWord.callKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have a1 : HasWord t 11 (endOf lo xs) := by
    apply HasWord.callKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have conn : HasWord t 9 a.b.connection := by
    apply HasWord.callKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h.conn.regKeep (by decide)
  have sp : HasWord t 2 (a.b.fp .linuxRV) := by
    apply HasWord.callKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact f.sp.regKeep (by decide)
  have keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a t) := by rw [same];exact h.outside
  have slice : Span a.b (bytes a t) lo (xs ++ tail) := by rw [same];exact span
  have carry : Carried a t choice := by
    constructor <;> apply HasWord.callKeep _ (by decide) <;> apply HasWord.regKeep _ (by decide)
    · exact h.tls.regKeep (by decide)
    · exact h.key.regKeep (by decide)
    · exact h.group.regKeep (by decide)
    · exact h.length.regKeep (by decide)
  refine ⟨t,.block path (launchScope e),⟨fr,keep,by rw [same];exact f.bank,?_,
    certifyReader e z fr keep slice pc sp ret a0 a1 conn,slice.readerWire r⟩,carry⟩
  change t.regs.get? .x10 = some lo at a0
  change t.regs.get? .x11 = some (endOf lo xs) at a1
  simp only [liveReader,reg,a0,a1,Option.getD_some]

end Quic.OnClientHello.RISCV64
