import Proofs.QuicHkdfExtractRISCV64Launch
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def startLog (base : Address) (s : RAMMachine) :=
  initLog base s ++ (zeroLog62 base s ++ (zeroLog76 base s ++
    (selectLog90 base s ++ (selectLog170 base s ++ launchLog base s))))

theorem start (e : Entry p base s perm) :
    ∃ t, Path base s (startLog base s) t ∧ Entered p base s t := by
  obtain ⟨u,r0,a,h,d⟩ := initHeaders e
  obtain ⟨v,r1,a',h',d',b⟩ := clear62 e a h d
  obtain ⟨w,r2,a'',h'',d'',b₁,b₂⟩ := clear76 e a' h' d' b
  obtain ⟨x,r3,k⟩ := select90 e a'' h'' d'' b₁
  have blank : Blank p s x 192 := by
    intro i hi
    have kept := k.keep i hi
    rw [plus] at kept
    exact kept.trans (b₂ i hi)
  obtain ⟨y,r4,m⟩ := select170 e k.pos k.held k.headers blank
  obtain ⟨t,r5,g⟩ := launch e m.pos m.held m.headers (Filled.keep k.filled m.keep) m.filled
  exact ⟨t,r0.trans (r1.trans (r2.trans (r3.trans (r4.trans r5)))),g⟩

theorem startPublic (h : Public p s t) : startLog base s = startLog base t := by
  simp only [startLog,initLog,saveLog,zeroLog62,zeroLog76,zeroLog,zeroIn,
    selectLog90,selectLog170,launchLog,slot,stack,h.1,h.2.1]

theorem startLength (base : Address) (s : RAMMachine) : (startLog base s).length ≤ 585 := by
  have k := copyLength base (stack s) (stack s) (pointers s).salt 100 136 32 (by decide)
  have m := copyLength base (stack s) (stack s) (pointers s).ikm 182 192 32 (by decide)
  have init : (initLog base s).length = 28 := rfl
  have l : (zeroLog62 base s).length = 31 := rfl
  have r : (zeroLog76 base s).length = 31 := rfl
  have call : (launchLog base s).length = 7 := rfl
  simp only [startLog,selectLog90,selectLog170,List.length_append,List.length_cons,
    List.length_nil,init,l,r,call]
  split <;> split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

#print axioms start
end Quic.HkdfExtract.RISCV64
