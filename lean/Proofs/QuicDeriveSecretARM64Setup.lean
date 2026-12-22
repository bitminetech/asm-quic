import Expected.QuicDeriveSecretARM64Outcome
import Proofs.QuicDeriveSecretARM64Resume
import Proofs.QuicDeriveSecretARM64Bridge
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u : State} {os : OS}

theorem bottomNat (e : Entry base delta s) : (bottom s).toNat = s.sp.toNat-1504 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base delta s) : free s a ↔ ¬within (bottom s) 1504 a := by
  unfold free within
  rw [bottomNat e]
  have := e.room
  omega

theorem Resumed.cell (h : Resumed base s t) (e : Entry base delta s)
    (a : Address) (far : free s a) (no : ¬region (tls s) 616 32 a) :
    t.mem.cells a = s.mem.cells a := by
  refine (h.frame a ?_ no).trans (savedAway s 6 (by decide) ?_)
  · unfold childFree
    unfold free at far
    omega
  · rintro i hi rfl
    exact slotBusy e hi far

theorem Resumed.hashed (h : Resumed base s t) (e : Entry base delta s) :
    Hashed (bottom s) 1504 (pointers s) (count s) s.mem.read8 t.mem.read8 := by
  refine ⟨h.source,?_⟩
  intro a far no
  have sep : ¬region (tls s) 616 32 a := by
    rintro ⟨i,hi,rfl⟩
    apply no
    change within (tls s+616) 32 (offset (pointers s).tls (616+i))
    rw [← contextAt (pointers s)]
    exact Quic.HkdfExtract.inside e.inputs.spans.context.bound hi
  simp only [Memory.read8,h.cell e a ((off e).mpr far) sep]

def setupLog (base : Address) : List Event :=
  [⟨base+52,4,[]⟩,
   ⟨base+56,4,[]⟩,
   ⟨base+60,4,[]⟩,
   ⟨base+64,4,[]⟩,
   ⟨base+68,4,[]⟩,
   ⟨base+72,4,[]⟩,
   ⟨base+76,4,[]⟩,
   ⟨base+80,4,[]⟩]

structure Ready (base : Address) (s t u : State) : Prop where
  pc : u.pc = expandPC base
  live : u.status = .Running
  sp : u.sp = stack s
  link : reg u 30 = base+84
  args : Quic.ExpandLabel.ARM64.pointers u = expandArgs (pointers s)
  mem : u.mem = t.mem

theorem setup (e : Entry base delta s) (h : Resumed base s t) :
    ∃ u, Path base t (setupLog base) u ∧ Ready base s t u := by
  have code : HasImage base t.mem := keptImage e (fun x fr o _ => h.cell e x fr (outsideRegion e o (by decide)))
  let v13 := t
  have pc13 : v13.pc = offset base (4*13) := h.pc
  have p13 := one (s:=v13) (k:=13) code (by decide) pc13 h.live dec13 (op13_eq _ _)
  let v14 := op13 v13
  have pc14 : v14.pc = offset base (4*14) := by
    change v13.pc + 4 = _
    rw [pc13,offset,BitVec.add_assoc];rfl
  have p14 := one (s:=v14) (k:=14) code (by decide) pc14 h.live dec14 (op14_eq _ _)
  let v15 := op14 v14
  have pc15 : v15.pc = offset base (4*15) := by
    change v14.pc + 4 = _
    rw [pc14,offset,BitVec.add_assoc];rfl
  have p15 := one (s:=v15) (k:=15) code (by decide) pc15 h.live dec15 (op15_eq _ _)
  let v16 := op15 v15
  have pc16 : v16.pc = offset base (4*16) := by
    change v15.pc + 4 = _
    rw [pc15,offset,BitVec.add_assoc];rfl
  have p16 := one (s:=v16) (k:=16) code (by decide) pc16 h.live dec16 (op16_eq _ _)
  let v17 := op16 v16
  have pc17 : v17.pc = offset base (4*17) := by
    change v16.pc + 4 = _
    rw [pc16,offset,BitVec.add_assoc];rfl
  have p17 := one (s:=v17) (k:=17) code (by decide) pc17 h.live dec17 (op17_eq _ _)
  let v18 := op17 v17
  have pc18 : v18.pc = offset base (4*18) := by
    change v17.pc + 4 = _
    rw [pc17,offset,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) pc18 h.live dec18 (op18_eq _ _)
  let v19 := op18 v18
  have pc19 : v19.pc = offset base (4*19) := by
    change v18.pc + 4 = _
    rw [pc18,offset,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) pc19 h.live dec19 (op19_eq _ _)
  let v20 := op19 v19
  have pc20 : v20.pc = offset base (4*20) := by
    change v19.pc + 4 = _
    rw [pc19,offset,BitVec.add_assoc];rfl
  have p20 := one (s:=v20) (k:=20) code (by decide) pc20 h.live dec20 (op20_eq _ _)
  refine ⟨op20 v20,p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans p20)))))),
    ?_,h.live,h.sp,?_,?_,rfl⟩
  · change v20.pc+(-17728) = _
    rw [pc20];rfl
  · change v20.pc+4 = _
    rw [pc20,offset,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk (reg t 21) (reg t 22) (reg t 23) (tls t + 616) 32 32 (reg t 24) = _
    rw [h.secret,h.label,h.length,h.bp,h.dst]
    rfl

end Quic.DeriveSecret.ARM64
