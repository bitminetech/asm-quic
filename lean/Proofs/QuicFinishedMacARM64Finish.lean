import Proofs.QuicFinishedMacARM64Mac
import Expected.QuicFinishedMacARM64Outcome
import Proofs.QuicHkdfExtractARM64End

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

def popLog (base : Address) (s : State) : List Event :=
  [⟨base+276,4,[]⟩] ++ restoreLog base (stack s)

theorem Started.finish (h : Started os base s t) (e : Entry os base s)
    (eff : Direct.ChildEffect (macLow s) (reg s 1) t u (salt s t) (macMessage s t))
    (rights : Retained t.mem u.mem) :
    ∃ out, Path (win os) base u (popLog base s) out ∧ Exit base s out := by
  have same (p : Address) (away : ¬ within (bottom s) 1680 p) (dst : ¬within (reg s 1) 32 p) :
      u.mem.cells p = t.mem.cells p := by
    apply eff.frame p _ _ dst
    · rw [within,macLow,spot,e.stack.index (by decide)]
      unfold within at away;omega
    · rw [macLow,spot,plus,within,e.stack.index (by decide)]
      unfold within at away;omega
  have stable : Stable s u.mem := by
    refine ⟨h.data.stable.keep.trans rights,?_⟩
    intro p hp
    refine Eq.trans (same p ?_ ?_) (h.data.stable.frame p hp)
    · rw [within,e.low]
      have := e.room
      rcases hp with f | spill
      · have := f.1
        unfold stackFree at this;omega
      · omega
    · rcases hp with f | spill
      · exact f.2.2
      · intro dst
        apply e.buffers.dst.apart p dst
        rw [within,e.low]
        have := e.room;omega
  have pc := eff.pc.trans h.link
  have p := one (s:=u) (k:=69) (stable.code e) (by decide) pc eff.live (dec69 (win os)) (op69_eq _ _)
  have frame : Written base s (op69 u) := by
    refine ⟨?_,eff.live,?_,stable⟩
    · change u.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change u.sp+272 = _
      rw [eff.sp,macLow,spot,plus]
      change spot s 1408 + 272 = _
      rw [← workSpot]
      unfold work stack
      bv_omega
  obtain ⟨out,restore,mem,sp,link,live,status,saved⟩ := restorePath e frame
  change out.mem = u.mem at mem
  refine ⟨out,p.trans restore,sp,link,live,status.trans eff.status,saved,?_⟩
  rw [mem]
  refine commit e.buffers h.data.result eff.result ?_
  intro a away dst
  have small : ¬within (bottom s) 1680 a := by unfold within at away ⊢;omega
  simp only [Memory.read8,same a small dst]

def transferLog (base : Address) (s : State) := checkLog base s ++ copySetup base
def packingLog (base : Address) (s : State) := reloadLog base s ++ macLog base

theorem tailRun (e : Entry os base s) (r : Supply os base delta s) (h : Ready base s t 148) :
    ∃ x y z, Path (win os) base t (transferLog base s) x ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s (tls s+616) 1488) x y ∧
      Path (win os) base y (packingLog base s) z ∧ Started os base s z := by
  obtain ⟨b,q,hb⟩ := check e h
  obtain ⟨x,f,hx⟩ := hb.start e
  obtain ⟨y,c,hy⟩ := hx.run e r
  obtain ⟨d,g,hd⟩ := reload e hy
  obtain ⟨z,k,hz⟩ := hd.start e r
  exact ⟨x,y,z,q.trans f,c,g.trans k,hz⟩

#print axioms Started.finish

end Quic.FinishedMac.ARM64
