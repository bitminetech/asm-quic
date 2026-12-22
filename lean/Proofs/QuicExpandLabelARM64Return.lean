import Proofs.QuicExpandLabelARM64Prepare
import Expected.QuicExpandLabelARM64Outcome

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

open Quic.HkdfExtract.ARM64 (Run)

theorem retained {xs} (run : Run base s xs t) : Retained s.mem t.mem := by
  have eq : evalSvc noSyscalls = noSyscalls := by
    funext st
    simp [evalSvc,noSyscalls,State.setStatus]
  induction run with
  | nil => exact keep _
  | @step p i s out rest _ _ _ _ _ _ ih =>
    have one := Quic.TPWrite.ARM64.Access.instruction s i
    rw [eq] at one
    exact one.trans ih


theorem preserve (e : Entry os base s) (h : Linked os base s t)
    (eff : Effect (bottom s) t u (parameters s))
    (rights : Retained t.mem u.mem) : Stable s u.mem := by
  refine ⟨h.fixed.stable.keep.trans rights,?_⟩
  intro p hp
  refine Eq.trans (eff.frame p ?_) (h.fixed.stable.frame p hp)
  rw [within,e.low]
  have := e.room
  rcases hp with off | spill
  · have := off.1
    unfold stackFree at this
    omega
  · omega

def outLog (base : Address) (s : State) : List Segment :=
  .body [plain base 109,plain base 110,plain base 111] ::
    routeLog base s (spot s 1232) (reg s 6) 112 (reg s 5).toNat

theorem outputPath (e : Entry os base s) (h : Linked os base s t)
    (eff : Effect (bottom s) t u (parameters s)) (rights : Retained t.mem u.mem) :
    ∃ v, Outer (win os) base u (outLog base s) v ∧ At base s v 536 ∧
      reg v 0 = atByte (reg s 6) (reg s 5).toNat ∧
      Post (bottom s) 1408 (pointers s) s.mem.read8 v.mem.read8 := by
  have stable := preserve e h eff rights
  have pc := eff.pc.trans h.link
  have code := stable.code e
  have p := one (s:=u) (k:=109) code (by decide) pc eff.live (dec109 (win os)) (op109_eq _ _)
  let w := op109 u
  have pc110 : w.pc = base+440 := by change u.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=w) (k:=110) code (by decide) pc110 eff.live (dec110 (win os)) (op110_eq _ _)
  let y := op110 w
  have pc111 : y.pc = base+444 := by change w.pc+4 = _;rw [pc110,BitVec.add_assoc];rfl
  have r := one (s:=y) (k:=111) code (by decide) pc111 eff.live (dec111 (win os)) (op111_eq _ _)
  let z := op111 y
  have sp := eff.sp.trans (workSpot s).symm
  have next : At base s z (4*112) := by
    refine ⟨?_,eff.live,sp,stable⟩
    change y.pc+4 = _
    rw [pc111,BitVec.add_assoc];rfl
  have dst : reg z 0 = reg s 6 := (eff.preserved ⟨8,by decide⟩).trans h.dst
  have src : reg z 1 = spot s 1232 := by
    change u.sp+400 = _
    rw [sp];exact workAdd s 400
  have size : reg z 2 = BitVec.ofNat 64 (reg s 5).toNat := by
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact (eff.preserved ⟨7,by decide⟩).trans h.length
  obtain ⟨g,sr,dr⟩ := outputTransfer e e.buffers.output e.outputWrite rfl rfl e.buffers.length
  obtain ⟨v,run,site,last,d⟩ := route (pc:=112) e (.inr (.inr rfl)) g sr dr next dst src size
  refine ⟨v,.cons (.body (p.trans (q.trans r))) run,site,last,?_,?_⟩
  · intro i hi
    change (reference (parameters s))[i]? = some (UInt8.ofBitVec (v.mem.read8 (atByte (reg s 6) i)))
    have value : v.mem.read8 (atByte (reg s 6) i) = u.mem.read8 (atByte (spot s 1232) i) := d.data i hi
    rw [value,plus]
    exact eff.result i hi
  · intro a off outside
    have sep : free s a := ⟨e.off.mpr off,outside⟩
    simp only [Memory.read8,site.fixed.clearRead e sep]

def endLog (base : Address) (s : State) : List Segment :=
  outLog base s ++ [.body (plain base 134 :: restoreLog base (stack s))]

theorem ended (e : Entry os base s) (h : Linked os base s t)
    (eff : Effect (bottom s) t u (parameters s)) (rights : Retained t.mem u.mem) :
    ∃ out, Outer (win os) base u (endLog base s) out ∧ Exit s out := by
  obtain ⟨v,run,site,last,post⟩ := outputPath e h eff rights
  have p := one (s:=v) (k:=134) (site.fixed.code e) (by decide) site.pc site.live (dec134 (win os)) (op134_eq _ _)
  have frame : Written base s (op134 v) := by
    refine ⟨?_,site.live,?_,site.fixed⟩
    · change v.pc+4 = _
      rw [site.pc,atByte,BitVec.add_assoc];rfl
    · change v.sp+464 = _
      rw [site.sp]
      unfold work stack
      bv_omega
  obtain ⟨out,restore,mem,sp,link,live,status,saved⟩ := restorePath e frame
  change out.mem = v.mem at mem
  refine ⟨out,run.trans (.cons (.body (p.trans restore)) (.done _)),sp,link,live,status.trans last,saved,?_⟩
  rw [mem];exact post

#print axioms ended
end Quic.ExpandLabel.ARM64
