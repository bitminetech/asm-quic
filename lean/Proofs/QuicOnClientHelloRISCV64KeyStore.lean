import Proofs.QuicOnClientHelloRISCV64KeyStoreSites

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def keyStoreLog (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1030,fetchWidth (address b.entry 1030) 1030,[]⟩,
   ⟨address b.entry 1032,fetchWidth (address b.entry 1032) 1032,[]⟩,
   ⟨address b.entry 1034,fetchWidth (address b.entry 1034) 1034,[(.write,cell p b 144,8)]⟩]

theorem keyStoreScope (e : Loaded l a) : Scoped .linuxRV a.b (keyStoreLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1030)
    (by change 1030 + _ ≤ 1482;have := (fw 1030).2;omega) (fw 1030).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1032)
    (by change 1032 + _ ≤ 1482;have := (fw 1032).2;omega) (fw 1032).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1034)
    (by change 1034 + _ ≤ 1482;have := (fw 1034).2;omega) (fw 1034).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 144) 8 from
        .inr (.inl (g.frameWord (off := 144) (by decide) (by decide)))))) ?_
  exact .empty

theorem keyStore (e : Loaded l a) (c : Children RAMMachine) {tag : Nat}
    (entry : ElementAt l a s (afterField .shareGroup) cur last xs ys q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((keyStoreLog .linuxRV a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .shareLength) cur last q mark ∧
      Window a.b (bytes a t) cur last xs ys ∧
      HasWord t 19 last ∧ HasWord t 23 last ∧
      TagAt a t tag := by
  have h := entry.val
  have g := h.scan
  have f := g.exit
  have geo := e.geometry
  obtain ⟨r0,pi⟩ := one_add e f.pc (lhs := 0) (rhs := 11) (dst := 5) (by decide +kernel)
    (inst1030 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.value rfl
  rw [show (0 : Address) + BitVec.ofNat 64 tag = BitVec.ofNat 64 tag by simp] at r0 pi
  let i := regStep l.actualEntry 1030 s 5 (BitVec.ofNat 64 tag)
  change At (a := a) l i 1032 at pi
  have w5 : HasWord i 5 (BitVec.ofNat 64 tag) := word_set (validReg _ (by decide)) _
  have w23 : HasWord i 23 last := entry.endPtr.regKeep (by decide)
  obtain ⟨r1,pv⟩ := one_add e pi (lhs := 0) (rhs := 23) (dst := 11) (by decide +kernel)
    (inst1032 i (e.controls _ pi.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl w23 rfl
  rw [show (0 : Address) + last = last by simp] at r1 pv
  let v := regStep l.actualEntry 1032 i 11 last
  change At (a := a) l v 1034 at pv
  have gv : ScanAt l a v 1034 q mark := (g.afterReg pi (by decide)).afterReg pv (by decide)
  have tagValue : HasWord v 5 (BitVec.ofNat 64 tag) := w5.regKeep (by decide)
  have stop : HasWord v 11 last := word_set (validReg _ (by decide)) _
  have start : HasWord v 10 cur := (h.next.regKeep (by decide)).regKeep (by decide)
  have limit : HasWord v 19 last := (h.limit.regKeep (by decide)).regKeep (by decide)
  have ok := wordSlot geo (d := 144) (by decide) (by decide)
  obtain ⟨r2,p1⟩ := one_store8 e pv (base := 2) (src := 5)
    (by decide +kernel) (inst1034 v (e.controls _ pv.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (cell .linuxRV a.b 144) gv.exit.sp tagValue 144 rfl rfl ok.1 ok.1.2.1
  let u := storeStep l.actualEntry 1034 v
    (a.physical (cell .linuxRV a.b 144)) 8 ((BitVec.ofNat 64 tag).setWidth (8*8))
  change At (a := a) l u 1036 at p1
  have store : bytes a u = written (bytes a s) (cell .linuxRV a.b 144) (BitVec.ofNat 64 tag) :=
    slot_store (s := v) (off := 1034) e ok
  have change := Edit.word (i := 144) geo (by decide) store
  have keep : Unpublished .linuxRV a.b (bytes a s) (bytes a u) :=
    fun v ok _ => change.outside geo (by decide) v ok
  have params : ∀ data, q.params = some data →
      wordAt (bytes a u) (cell .linuxRV a.b 152) = mark ∧
      wordAt (bytes a u) (cell .linuxRV a.b 160) = endOf mark data := by
    intro data eq
    rw [change.atWord geo (k := 152) (by decide) (by decide),change.atWord geo (k := 160) (by decide) (by decide)]
    exact g.params _ eq
  have g1 : ScanAt l a u 1036 q mark :=
    ⟨⟨p1,gv.exit.sp.storeKeep,keptLocal geo change (by decide) f.bank⟩,
      g.outside.trans keep,g.deferred.preserved geo keep,gv.conn.storeKeep,gv.limit.storeKeep,
      gv.work.storeKeep,gv.tls.storeKeep,gv.base.storeKeep,gv.key.storeKeep,gv.group.storeKeep,
      gv.flags.storeKeep,params⟩
  have events : [observe (address l.actualEntry 1030) 1030 s,observe (address l.actualEntry 1032) 1032 i,
      observe (address l.actualEntry 1034) 1034 v] = keyStoreLog .linuxRV a.b := by
    have eq : reg v .x2 + 144 = cell .linuxRV a.b 144 := by rw [reg2 gv.exit.sp];rfl
    unfold keyStoreLog
    rw [e.located.entry,← eq];rfl
  have path := r0.path.append (r1.path.append r2.path)
  change Path engine .linuxRV a.b [observe (address l.actualEntry 1030) 1030 s,
    observe (address l.actualEntry 1032) 1032 i,observe (address l.actualEntry 1034) 1034 v] s u at path
  rw [events] at path
  refine ⟨_,.block path (keyStoreScope e),⟨g1,start.storeKeep,stop.storeKeep⟩,
    ⟨h.input.span.preserved geo keep,h.input.extent⟩,limit.storeKeep,(w23.regKeep (by decide)).storeKeep,?_⟩
  unfold TagAt
  rw [store,Quic.StreamFree.Registered.wordWritten]

end Quic.OnClientHello.RISCV64.Inner
