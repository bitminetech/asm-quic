import Proofs.QuicOnClientHelloARM64KeyFitSites

namespace Quic.OnClientHello.ARM64.Inner
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Arm64

def keyFitLog (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1568,4,[]⟩,
   ⟨b.entry+1572,4,[]⟩,
   ⟨b.entry+1576,4,[]⟩]

theorem keyFitScope (e : Loaded l a) : Scoped os.profile a.b (keyFitLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1568)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1572)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem keyFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Arm64.State) {tag : Nat}
    (entry : ElementAt a s (afterField .shareLength) cur last xs ys q mark n)
    (key : TagAt a s tag) :
    ∃ t, Route engine os.profile a.b c ((keyFitLog os.profile a.b).map Observation.step) s t ∧
      (if xs.length < n then ScanAt a t 1972 q mark
       else ElementAt a t 1580 cur last xs ys q mark n ∧
        TagAt a t tag ∧ reg t 10 = cur + BitVec.ofNat 64 n) := by
  have h := entry.val
  have g := h.scan
  have f := g.exit
  have eq : last.toNat < (cur + BitVec.ofNat 64 n).toNat ↔ xs.length < n := by
    rw [h.input.span.candidate room h.bound,← h.input.extent]
    omega
  have p0 : s.pc = a.b.entry + 1568 := f.pc
  have r0 := at_inst1568 e f.frame f.live p0
  let u := inst1568 s
  have p1 : u.pc = a.b.entry + 1572 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1572 (s := u) e f.frame f.live p1
  let v := inst1572 u
  have p2 : v.pc = a.b.entry + 1576 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1576 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (keyFitLog os.profile a.b) s (inst1576 v) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .HI v.pstate = decide (xs.length < n) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 0 + reg s 1) (~~~reg s 25) true).2 = _
    rw [unsignedHi,h.next,h.value,entry.endPtr]
    simp only [eq]
  have run := Route.block (c := c) path (keyFitScope e)
  rw [inst1576,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : v.pc + 396 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : v.pc + 4 = a.b.entry + 1580 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.value,h.bound,h.limit⟩,
      entry.endPtr⟩,key,?_⟩
    change reg s 0 + reg s 1 = _
    rw [h.next,h.value]

end Quic.OnClientHello.ARM64.Inner
