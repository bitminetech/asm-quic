import Proofs.QuicOnClientHelloARM64Retry

namespace Quic.OnClientHello.ARM64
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
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def keyChoiceLog (b : Buffers) : List Event :=
  [⟨b.entry+1892,4,[]⟩,
   ⟨b.entry+1896,4,[]⟩,
   ⟨b.entry+1900,4,[]⟩,
   ⟨b.entry+1904,4,[]⟩,
   ⟨b.entry+1908,4,[]⟩,
   ⟨b.entry+1912,4,[]⟩]

theorem keyChoiceScope (e : Loaded l a) : Scoped os.profile a.b (keyChoiceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1892)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1896)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1900)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1904)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1908)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1912)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def acceptLog (_p : Profile) (b : Buffers) (_key : Share) := keyChoiceLog b

theorem acceptCost (p : Profile) (b : Buffers) (key : Share) :
    (acceptLog p b key).length ≤ 12 := Nat.le_of_ble_eq_true rfl

theorem acceptRun (e : Loaded l a) (c : Children Arm64.State) {key : Share}
    (h : FlagsAt a s 1892 q mark) (someKey : q.share = some key) (params : q.params = some payload)
    (shape : (key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65)) :
    ∃ t, Route engine os.profile a.b c ((acceptLog os.profile a.b key).map Observation.step) s t ∧
      Selected a t mark payload (.accept key) := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1892 := f.pc
  have r0 := at_inst1892 (s := s) e f.frame f.live p0
  let u1 := inst1892 s
  have p1 : u1.pc = a.b.entry + 1896 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1896 (s := u1) e f.frame f.live p1
  let u2 := inst1896 u1
  have p2 : u2.pc = a.b.entry + 1900 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1900 (s := u2) e f.frame f.live p2
  let u3 := inst1900 u2
  have p3 : u3.pc = a.b.entry + 1904 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1904 (s := u3) e f.frame f.live p3
  let u4 := inst1904 u3
  have p4 : u4.pc = a.b.entry + 1908 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1908 (s := u4) e f.frame f.live p4
  let u5 := inst1908 u4
  have p5 : u5.pc = a.b.entry + 1912 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst1912 (s := u5) e f.frame f.live p5
  let u6 := inst1912 u5
  have p6 : u6.pc = a.b.entry + 1944 := by
    change u5.pc + 32 = _
    rw [p5,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (keyChoiceLog a.b) s u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  have group := g.group
  have ptr := g.key
  rw [chosenGroup,someKey] at group
  rw [chosenKey,someKey] at ptr
  refine ⟨_,.block path (keyChoiceScope e),⟨f.frame,f.live,p6,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred _ params,g.conn,g.tls,?_,group,?_,g.params _ params⟩
  · change reg s 24 - reg s 27 = _
    rw [ptr,g.base];rfl
  · change (if ConditionHolds .EQ (AddWithCarry64 (reg s 26) (~~~29#64) true).2 then
        (32 : Address) else 65) = BitVec.ofNat 64 key.count
    change reg s 26 = BitVec.ofNat 64 key.group at group
    rw [group]
    rcases shape with ⟨grp,len⟩|⟨grp,len⟩ <;> rw [grp,len] <;> rfl

end Quic.OnClientHello.ARM64
