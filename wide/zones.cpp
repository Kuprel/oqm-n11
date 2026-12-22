// Integer projection check for zonal signs. See the accompanying proof.
#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>

using I = __int128;
using L = long long;
constexpr I D = I(1) << 22, S = I(1) << 52;
constexpr I Q = I(1) << 86, R = I(1) << 85;
constexpr int count = 4000;
using Column = std::array<I, count>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid zonal projection");
}

I nearest(I x, I y) {
    return (x + (x >= 0 ? y / 2 : -y / 2)) / y;
}

// Add w times (2n+1) integral from h/D to 1 of P_n.
// Two meshes, different rounding and two integral identities.
void contribute(int h, int w, Column &a, Column &b) {
    I p = Q, q = h * (Q / D), u = R, v = h * (R / D);
    for (int n = 1; n < 2 * count; ++n) {
        I div = (n + 1) * D;
        I mul = (2 * n + 1) * I(h);
        I next = (mul * q - n * D * p) / div;
        I other = nearest(mul * v - n * D * u, div);
        require(-2*Q <= next && next <= 2*Q && -2*R <= other && other <= 2*R);
        if (n & 1) {
            a[n / 2] += w * (p - next);
            b[n / 2] += w * ((2 * n + 1) * (D * u - h * v) / div);
        }
        p = q; q = next;
        u = v; v = other;
    }
}

int main() {
    int number;
    require(std::scanf("%d", &number) == 1 && 0 < number && number < 1024);
    for (int i = 0; i < number; ++i) {
        int m;
        require(std::scanf("%d", &m) == 1 && 0 <= m && m <= 512);
        Column a{}, b{};
        int prev = int(D);
        for (int j = 0; j < m; ++j) {
            int h;
            require(std::scanf("%d", &h) == 1 && 0 < h && h < prev);
            contribute(h, (j & 1) ? -2 : 2, a, b);
            prev = h;
        }
        contribute(0, (m & 1) ? -1 : 1, a, b);
        for (int j = 0; j < count; ++j) {
            I x = a[j] / (Q / S), y = b[j] / (R / S);
            require(-128*S <= x && x <= 128*S && -128*S <= y && y <= 128*S);
            require(-14 <= x - y && x - y <= 14);
            require(std::printf("%lld %lld\n", L(x), L(y)) > 0);
        }
    }
    require(std::fflush(stdout) == 0);
}
