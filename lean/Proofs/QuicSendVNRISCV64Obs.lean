import Proofs.QuicSendVNRISCV64Clear
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


theorem obs30 (base : Address) (r : HasWord t 18 a) :
    observe (offset base 30) 30 t = touch base 30 false (a + 8) 8 := by
  rw [← reg18 r];rfl

theorem obs34 (base : Address) (r : HasWord t 18 a) :
    observe (offset base 34) 34 t = touch base 34 false (a + 24) 8 := by
  rw [← reg18 r];rfl

theorem obs52 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 52) 52 t = touch base 52 true (a + 128) 8 := by
  rw [← reg2 r];rfl

theorem obs54 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 54) 54 t = touch base 54 true (a + 136) 8 := by
  rw [← reg2 r];rfl

theorem obs56 (base : Address) (r : HasWord t 26 a) :
    observe (offset base 56) 56 t = touch base 56 false (a + 8) 8 := by
  rw [← reg26 r];rfl

theorem obs72 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 72) 72 t = touch base 72 false (a + 144) 8 := by
  rw [← reg2 r];rfl

theorem obs74 (base : Address) (r : HasWord t 26 a) :
    observe (offset base 74) 74 t = touch base 74 false (a + 8) 8 := by
  rw [← reg26 r];rfl

theorem obs82 (base : Address) (r : HasWord t 21 a) :
    observe (offset base 82) 82 t = touch base 82 false (a + 16) 8 := by
  rw [← reg21 r];rfl

theorem obs86 (base : Address) (r : HasWord t 20 a) :
    observe (offset base 86) 86 t = touch base 86 true (a + 16) 8 := by
  rw [← reg20 r];rfl

theorem obs102 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 102) 102 t = touch base 102 true (a + 112) 8 := by
  rw [← reg2 r];rfl

theorem obs106 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 106) 106 t = touch base 106 true (a + 120) 8 := by
  rw [← reg2 r];rfl

theorem obs122 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 122) 122 t = touch base 122 false (a + 120) 8 := by
  rw [← reg2 r];rfl

theorem obs126 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 126) 126 t = touch base 126 false (a + 112) 8 := by
  rw [← reg2 r];rfl

theorem obs142 (base : Address) (r : HasWord t 11 a) :
    observe (offset base 142) 142 t = touch base 142 false a 8 := by
  rw [← reg11 r];rfl

theorem obs144 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 144) 144 t = touch base 144 true a 8 := by
  rw [← reg10 r];rfl

theorem obs156 (base : Address) (r : HasWord t 11 a) :
    observe (offset base 156) 156 t = touch base 156 false a 1 := by
  rw [← reg11 r];rfl

theorem obs160 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 160) 160 t = touch base 160 true a 1 := by
  rw [← reg10 r];rfl

theorem obs172 (base : Address) (r : HasWord t 20 a) :
    observe (offset base 172) 172 t = touch base 172 true (a + 56) 8 := by
  rw [← reg20 r];rfl

theorem obs188 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 188) 188 t = touch base 188 false a 1 := by
  rw [← reg22 r];rfl

theorem obs196 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 196) 196 t = touch base 196 true a 1 := by
  rw [← reg22 r];rfl

theorem obs200 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 200) 200 t = touch base 200 true (a + 1) 1 := by
  rw [← reg22 r];rfl

theorem obs204 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 204) 204 t = touch base 204 true (a + 2) 1 := by
  rw [← reg22 r];rfl

theorem obs208 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 208) 208 t = touch base 208 true (a + 3) 1 := by
  rw [← reg22 r];rfl

theorem obs212 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 212) 212 t = touch base 212 true (a + 4) 1 := by
  rw [← reg22 r];rfl

theorem obs216 (base : Address) (r : HasWord t 18 a) :
    observe (offset base 216) 216 t = touch base 216 false (a + 24) 8 := by
  rw [← reg18 r];rfl

theorem obs220 (base : Address) (r : HasWord t 22 a) :
    observe (offset base 220) 220 t = touch base 220 true (a + 5) 1 := by
  rw [← reg22 r];rfl

theorem obs228 (base : Address) (r : HasWord t 18 a) :
    observe (offset base 228) 228 t = touch base 228 false (a + 16) 8 := by
  rw [← reg18 r];rfl

theorem obs232 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 232) 232 t = touch base 232 true (a + 112) 8 := by
  rw [← reg2 r];rfl

theorem obs236 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 236) 236 t = touch base 236 true (a + 120) 8 := by
  rw [← reg2 r];rfl

theorem obs252 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 252) 252 t = touch base 252 false (a + 120) 8 := by
  rw [← reg2 r];rfl

theorem obs256 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 256) 256 t = touch base 256 false (a + 112) 8 := by
  rw [← reg2 r];rfl

theorem obs272 (base : Address) (r : HasWord t 11 a) :
    observe (offset base 272) 272 t = touch base 272 false a 8 := by
  rw [← reg11 r];rfl

theorem obs274 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 274) 274 t = touch base 274 true a 8 := by
  rw [← reg10 r];rfl

theorem obs286 (base : Address) (r : HasWord t 11 a) :
    observe (offset base 286) 286 t = touch base 286 false a 1 := by
  rw [← reg11 r];rfl

theorem obs290 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 290) 290 t = touch base 290 true a 1 := by
  rw [← reg10 r];rfl

theorem obs302 (base : Address) (r : HasWord t 18 a) :
    observe (offset base 302) 302 t = touch base 302 false (a + 8) 8 := by
  rw [← reg18 r];rfl

theorem obs306 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 306) 306 t = touch base 306 true a 1 := by
  rw [← reg10 r];rfl

theorem obs312 (base : Address) (r : HasWord t 18 a) :
    observe (offset base 312) 312 t = touch base 312 false a 8 := by
  rw [← reg18 r];rfl

theorem obs316 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 316) 316 t = touch base 316 true (a + 112) 8 := by
  rw [← reg2 r];rfl

theorem obs320 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 320) 320 t = touch base 320 true (a + 120) 8 := by
  rw [← reg2 r];rfl

theorem obs336 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 336) 336 t = touch base 336 false (a + 120) 8 := by
  rw [← reg2 r];rfl

theorem obs340 (base : Address) (r : HasWord t 2 a) :
    observe (offset base 340) 340 t = touch base 340 false (a + 112) 8 := by
  rw [← reg2 r];rfl

theorem obs356 (base : Address) (r : HasWord t 11 a) :
    observe (offset base 356) 356 t = touch base 356 false a 8 := by
  rw [← reg11 r];rfl

theorem obs358 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 358) 358 t = touch base 358 true a 8 := by
  rw [← reg10 r];rfl

theorem obs370 (base : Address) (r : HasWord t 11 a) :
    observe (offset base 370) 370 t = touch base 370 false a 1 := by
  rw [← reg11 r];rfl

theorem obs374 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 374) 374 t = touch base 374 true a 1 := by
  rw [← reg10 r];rfl

theorem obs386 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 386) 386 t = touch base 386 true a 1 := by
  rw [← reg10 r];rfl

theorem obs390 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 390) 390 t = touch base 390 true (a + 1) 1 := by
  rw [← reg10 r];rfl

theorem obs394 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 394) 394 t = touch base 394 true (a + 2) 1 := by
  rw [← reg10 r];rfl

theorem obs400 (base : Address) (r : HasWord t 10 a) :
    observe (offset base 400) 400 t = touch base 400 true (a + 3) 1 := by
  rw [← reg10 r];rfl

end Quic.SendVN.RISCV64
