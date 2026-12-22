import Proofs.QuicOnFinARM64Compare
namespace Quic.OnFin.ARM64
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


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

def equalLog (base sp : Address) : List Quic.Equal.ARM64.Event :=
  let pc := equalPC base
  [(pc, some (sp+64,8),none),(Quic.Equal.ARM64.site pc 1,none,none)] ++
    Quic.Equal.ARM64.loopTrace pc (sp+32) sp (sp+72) 32

structure Compared (base : Address) (s t : State) : Prop where
  pc : t.pc = base+140
  live : t.status = .Running
  sp : t.sp = work s
  clean : Clean s t.mem
  result : mask (t.mem.read64 (work s+72)) = status (pointers base s) (count s) s.mem.read8

theorem compareRun (e : Entry os base s) (r : Supply os base delta s) (h : Compare base s t) :
    ∃ u, Quic.Equal.ARM64.Executes (equalPC base) (equalLog base (work s)) t u ∧
      (equalLog base (work s)).length = 235 ∧ Compared base s u := by
  obtain ⟨u,path,n,pc,live,_,_,_,_,mem,frame,_⟩ := Quic.Equal.ARM64.fetchedCall _ _ (h.entry e r)
  have trace : Quic.Equal.ARM64.traceAt (equalPC base) t = equalLog base (work s) := by
    rw [Quic.Equal.ARM64.traceAt,h.count32,Quic.Equal.ARM64.entryTrace,h.wire,h.mac,h.size,h.dst]
    rfl
  rw [trace] at path n
  rw [h.count32] at n mem
  rw [h.dst] at mem
  refine ⟨u,path,n,pc.trans h.link,live,?_,?_,?_⟩
  · exact (congrArg State.sp frame.2).trans h.sp
  · rw [mem];exact h.clean.word e _ _ (i:=72) rfl (by decide)
  · rw [mem,word_roundtrip]
    exact h.result

theorem Clean.pair (c : Clean s m) (e : Entry os base s) (sp : a = work s)
    (hi : i+16 ≤ 80) :
    Clean s ((m.write64 (offset a i) 0).write64 (offset a i+8) 0) := by
  rw [sp]
  apply (c.word e _ 0 (i:=i) rfl (by omega)).word e _ _ (i:=i+8) _ (by omega)
  exact plus _ i 8

theorem pairGrant (e : Entry os base s) (c : Clean s m) (sp : a = work s)
    (i : Nat) (hi : i+16 ≤ 80) :
    m.canWrite (offset a i) 8 = true ∧ m.canWrite (offset a i+8) 8 = true := by
  rw [sp,show offset (work s) i+8 = offset (work s) (i+8) from plus _ i 8]
  exact ⟨grantW c.stable.keep e (by omega),grantW c.stable.keep e (by omega)⟩

end Quic.OnFin.ARM64
