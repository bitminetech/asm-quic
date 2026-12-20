import Proofs.QuicOnClientHelloRISCV64Position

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
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag : Nat}

theorem keptLocal {m t : Bytes} {i j : Nat}
    (g : Geometry .linuxRV a.b) (edit : Edit .linuxRV a.b m t i j) (limit : 104 ≤ i)
    (h : Saved .linuxRV a.b m (saved a.initial)) :
    Saved .linuxRV a.b t (saved a.initial) := by
  constructor
  intro k v mem
  have fits : k + 8 ≤ frame .linuxRV ∧ k+8 ≤ 104 := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      decide
  rw [edit.atWord g fits.1 (.inl (Nat.le_trans fits.2 limit)),h.value k v mem]

def positionLengthLog (b : Buffers) : List Event :=
  [⟨address b.entry 520,fetchWidth (address b.entry 520) 520,[(.write,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 522,fetchWidth (address b.entry 522) 522,[]⟩]

theorem positionLengthScope (e : Loaded l a) : Scoped .linuxRV a.b (positionLengthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 520)
    (by change 520 + _ ≤ 1482;have := (fw 520).2;omega) (fw 520).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 144) 8 from
        .inr (.inl (g.frameWord (off := 144) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 522)
    (by change 522 + _ ≤ 1482;have := (fw 522).2;omega) (fw 522).1 noAccess) ?_
  exact .empty

theorem positionLength (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 520 cur xs q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((positionLengthLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .length) cur q mark ∧ Span a.b (bytes a t) cur xs ∧
      TagAt a t tag := by
  have g := h.scan
  have f := g.exit
  have geo := e.geometry
  have ok := wordSlot geo (d := 144) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e f.pc (base := 2) (src := 11)
    (by decide +kernel) (inst520 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (cell .linuxRV a.b 144) f.sp h.value 144 rfl rfl ok.1 ok.1.2.1
  let u := storeStep l.actualEntry 520 s
    (a.physical (cell .linuxRV a.b 144)) 8 ((BitVec.ofNat 64 tag).setWidth (8*8))
  change At (a := a) l u 522 at p1
  have store : bytes a u = written (bytes a s) (cell .linuxRV a.b 144) (BitVec.ofNat 64 tag) :=
    slot_store (s := s) (off := 520) e ok
  have change := Edit.word (i := 144) geo (by decide) store
  have keep : Unpublished .linuxRV a.b (bytes a s) (bytes a u) :=
    fun v ok _ => change.outside geo (by decide) v ok
  have params : ∀ data, q.params = some data →
      wordAt (bytes a u) (cell .linuxRV a.b 152) = mark ∧
      wordAt (bytes a u) (cell .linuxRV a.b 160) = endOf mark data := by
    intro data eq
    rw [change.atWord geo (k := 152) (by decide) (by decide),change.atWord geo (k := 160) (by decide) (by decide)]
    exact g.params _ eq
  have g1 : ScanAt l a u 522 q mark :=
    ⟨⟨p1,f.sp.storeKeep,keptLocal geo change (by decide) f.bank⟩,
      g.outside.trans keep,g.deferred.preserved geo keep,g.conn.storeKeep,g.limit.storeKeep,
      g.work.storeKeep,g.tls.storeKeep,g.base.storeKeep,g.key.storeKeep,g.group.storeKeep,
      g.flags.storeKeep,params⟩
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst522 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl g1.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let t := regStep l.actualEntry 522 u 11 a.b.stop
  change At (a := a) l t 524 at p2
  have events : [observe (address l.actualEntry 520) 520 s,observe (address l.actualEntry 522) 522 u] =
      positionLengthLog a.b := by
    have eq : reg s .x2 + 144 = cell .linuxRV a.b 144 := by rw [reg2 f.sp];rfl
    unfold positionLengthLog
    rw [e.located.entry,← eq];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s t at path
  rw [events] at path
  have start : HasWord u 10 cur := h.next.storeKeep
  refine ⟨_,.block path (positionLengthScope e),
    ⟨g1.afterReg p2 (by decide),start.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    h.input.preserved geo keep,?_⟩
  change wordAt (bytes a u) _ = _
  rw [store,Quic.StreamFree.Registered.wordWritten]

end Quic.OnClientHello.RISCV64
