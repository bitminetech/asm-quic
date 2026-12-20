import Proofs.QuicOnClientHelloMarkPair
import Proofs.QuicOnClientHelloRISCV64Duplicate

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def saveParamsLog (b : Buffers) : List Event :=
  [⟨address b.entry 1298,fetchWidth (address b.entry 1298) 1298,[(.write,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 1300,fetchWidth (address b.entry 1300) 1300,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 1302,fetchWidth (address b.entry 1302) 1302,[]⟩,
   ⟨address b.entry 1306,fetchWidth (address b.entry 1306) 1306,[]⟩]

theorem saveParamsScope (e : Loaded l a) : Scoped .linuxRV a.b (saveParamsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1298)
    (by change 1298 + _ ≤ 1482;have := (fw 1298).2;omega) (fw 1298).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 152) 8 from
        .inr (.inl (g.frameWord (off := 152) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1300)
    (by change 1300 + _ ≤ 1482;have := (fw 1300).2;omega) (fw 1300).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 160) 8 from
        .inr (.inl (g.frameWord (off := 160) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1302)
    (by change 1302 + _ ≤ 1482;have := (fw 1302).2;omega) (fw 1302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1306)
    (by change 1306 + _ ≤ 1482;have := (fw 1306).2;omega) (fw 1306).1 noAccess) ?_
  exact .empty

theorem saveParameters (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkAt l a s 1298 cur payload xs q mark) (fresh : q.params = none) :
    ∃ t, Route engine .linuxRV a.b c ((saveParamsLog a.b).map Observation.step) s t ∧
      LoopAt l a t 458 (endOf cur payload) xs (remember q payload) cur := by
  have g := h.loop.scan
  have f := g.exit
  have geo := e.geometry
  have ok0 := wordSlot geo (d := 152) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e f.pc (base := 2) (src := 10)
    (by decide +kernel) (inst1298 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (cell .linuxRV a.b 152) f.sp h.start 152 rfl rfl ok0.1 ok0.1.2.1
  let u := storeStep l.actualEntry 1298 s
    (a.physical (cell .linuxRV a.b 152)) 8 (cur.setWidth (8*8))
  change At (a := a) l u 1300 at p1
  have lo : bytes a u = written (bytes a s) (cell .linuxRV a.b 152) cur :=
    slot_store (s := s) (off := 1298) e ok0
  have sp1 : HasWord u 2 (a.b.fp .linuxRV) := f.sp.storeKeep
  have last : HasWord u 19 (endOf cur payload) := h.loop.cursor.storeKeep
  have ok1 := wordSlot geo (d := 160) (by decide) (by decide)
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 19)
    (by decide +kernel) (inst1300 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (cell .linuxRV a.b 160) sp1 last 160 rfl rfl ok1.1 ok1.1.2.1
  let v := storeStep l.actualEntry 1300 u
    (a.physical (cell .linuxRV a.b 160)) 8 ((endOf cur payload).setWidth (8*8))
  change At (a := a) l v 1302 at p2
  have hi : bytes a v = written (bytes a u) (cell .linuxRV a.b 160) (endOf cur payload) :=
    slot_store (s := u) (off := 1300) e ok1
  obtain ⟨edit,start,finish⟩ := markPair (d := 152) geo (by decide) lo hi
  have keep : Unpublished .linuxRV a.b (bytes a s) (bytes a v) :=
    fun x ok _ => edit.outside geo (by decide) x ok
  have held {i : Nat} {x : Address} (before : HasWord s i x) : HasWord v i x := by
    have mid : HasWord u i x := before.storeKeep
    exact mid.storeKeep
  obtain ⟨r2,p3⟩ := one_ori e p2 (src := 21) (dst := 21)
    (by decide +kernel) (inst1302 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ (held g.flags) 16 rfl
  let w := regStep l.actualEntry 1302 v 21 (indicators q ||| 16)
  change At (a := a) l w 1306 at p3
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 458) (by decide +kernel)
    (inst1306 w (e.controls _ p3.frame).2.1) (-848) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1298) 1298 s,observe (address l.actualEntry 1300) 1300 u,
      observe (address l.actualEntry 1302) 1302 v,observe (address l.actualEntry 1306) 1306 w] =
      saveParamsLog a.b := by
    have eq0 : reg s .x2 + 152 = cell .linuxRV a.b 152 := by rw [reg2 f.sp];rfl
    have eq1 : reg u .x2 + 160 = cell .linuxRV a.b 160 := by rw [reg2 sp1];rfl
    unfold saveParamsLog
    rw [e.located.entry,← eq0,← eq1];rfl
  have path := r0.path.append (r1.path.append (r2.path.append r3.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have moved {i : Nat} {x : Address} (diff : xreg i ≠ xreg 21)
      (before : HasWord s i x) : HasWord w i x := (held before).regKeep diff
  have mem : bytes a w = bytes a v := bytes_mem_congr rfl
  have state : ScanAt l a w 1306 (remember q payload) cur := by
    refine ⟨⟨p3,moved (i := 2) (by decide) f.sp,?_⟩,
      ?_,?_,moved (i := 9) (by decide) g.conn,moved (i := 20) (by decide) g.limit,
      moved (i := 26) (by decide) g.work,moved (i := 18) (by decide) g.tls,
      moved (i := 25) (by decide) g.base,moved (i := 22) (by decide) g.key,
      moved (i := 24) (by decide) g.group,?_,?_⟩
    · rw [mem]
      exact keptLocal geo edit (by decide) f.bank
    · rw [mem]
      exact g.outside.trans keep
    · rw [mem]
      exact rememberDeferred (h.input.preserved geo keep)
    · rw [rememberParams fresh]
      exact word_set (validReg _ (by decide)) _
    · rw [mem]
      intro data eq
      change some payload = some data at eq
      cases eq
      exact ⟨start,finish⟩
  have cursor : HasWord w 19 (endOf cur payload) := moved (i := 19) (by decide) h.loop.cursor
  let t := jumpStep l.actualEntry 1306 w (address l.actualEntry 458)
  have eq : bytes a t = bytes a v := bytes_mem_congr rfl
  refine ⟨t,.block path (saveParamsScope e),state.jump p4,?_,cursor.jump⟩
  rw [eq]
  exact h.loop.input.preserved geo keep

end Quic.OnClientHello.RISCV64
